// server.js - Arena multiplayer server (Node.js + ws)
// Setup:  npm install
// Run:    node server.js
// Open:   http://localhost:8080  (phones on the same Wi-Fi: http://<your-PC-IP>:8080)

const http = require('http');
const fs = require('fs');
const path = require('path');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 8080;
const SIM_HZ = 30;            // physics / game logic ticks per second
const BROADCAST_HZ = 20;      // state updates sent to clients per second
const MAX_PLAYERS = 8;
const MATCH_MS = 5 * 60 * 1000;
const RESULTS_MS = 8000;
const RESPAWN_MS = 3000;
const RELOAD_MS = 1600;
const FIRE_INTERVAL = 0.12;   // seconds between shots
const MOVE_SPEED = 5.5;
const PLAYER_R = 0.4;
const ARENA_LIMIT = 39;

const now = () => Date.now();
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

// ---------- Map (keep in sync with index.html) ----------
const obstacles = [];
function addBox(x, z, w, d, h) {
  obstacles.push({ minX: x - w / 2, maxX: x + w / 2, minZ: z - d / 2, maxZ: z + d / 2, maxY: h });
}
addBox(0, -40, 80, 2, 6);
addBox(0, 40, 80, 2, 6);
addBox(-40, 0, 2, 80, 6);
addBox(40, 0, 2, 80, 6);
[
  [-10, -10, 4, 4, 2.5], [10, 10, 4, 4, 2.5], [-12, 12, 6, 1, 1.2], [12, -12, 1, 6, 1.2],
  [0, 0, 3, 3, 3], [-22, 0, 2, 10, 2.5], [22, 0, 2, 10, 2.5], [0, -22, 10, 2, 2.5],
  [0, 22, 10, 2, 2.5], [-25, -25, 5, 5, 2], [25, 25, 5, 5, 2], [-25, 25, 4, 4, 3], [25, -25, 4, 4, 3]
].forEach(([x, z, w, d, h]) => addBox(x, z, w, d, h));

function collides(x, z, r) {
  return obstacles.some(o => x > o.minX - r && x < o.maxX + r && z > o.minZ - r && z < o.maxZ + r);
}

// ---------- Ray tests ----------
// Ray vs axis-aligned box (slab method). Returns entry distance or Infinity.
function rayBox(o, ox, oy, oz, dx, dy, dz, maxT) {
  let tmin = 0, tmax = maxT;
  const slabs = [[ox, dx, o.minX, o.maxX], [oy, dy, 0, o.maxY], [oz, dz, o.minZ, o.maxZ]];
  for (const [p, d, lo, hi] of slabs) {
    if (Math.abs(d) < 1e-9) { if (p < lo || p > hi) return Infinity; continue; }
    let t1 = (lo - p) / d, t2 = (hi - p) / d;
    if (t1 > t2) [t1, t2] = [t2, t1];
    tmin = Math.max(tmin, t1);
    tmax = Math.min(tmax, t2);
    if (tmin > tmax) return Infinity;
  }
  return tmin;
}

// Ray vs player (vertical cylinder). Returns { t, head }.
function rayPlayer(p, o, d, maxT) {
  const fx = o.x - p.x, fz = o.z - p.z;
  const a = d.x * d.x + d.z * d.z;
  if (a < 1e-9) return { t: Infinity };
  const b = 2 * (fx * d.x + fz * d.z);
  const c = fx * fx + fz * fz - PLAYER_R * PLAYER_R;
  const disc = b * b - 4 * a * c;
  if (disc < 0) return { t: Infinity };
  const s = Math.sqrt(disc);
  let t = (-b - s) / (2 * a);
  if (t < 0) t = (-b + s) / (2 * a);
  if (t < 0 || t > maxT) return { t: Infinity };
  const y = o.y + d.y * t;
  if (y < 0 || y > 1.8) return { t: Infinity };
  return { t, head: y > 1.45 };
}

function dirFromAngles(yaw, pitch) {
  const cp = Math.cos(pitch);
  return { x: -Math.sin(yaw) * cp, y: Math.sin(pitch), z: -Math.cos(yaw) * cp };
}

// ---------- Rooms and players ----------
const rooms = new Map();

function makePlayer(id, ws) {
  return {
    id, ws, name: 'Player', room: null,
    x: 0, z: 0, yaw: 0, pitch: 0,
    hp: 100, alive: false, ammo: 12, reserve: 60,
    reloadEnd: 0, fireCd: 0, kills: 0, deaths: 0, lastHit: 0, respawnAt: 0,
    input: { fwd: 0, side: 0, firing: false }
  };
}

function createRoom(name) {
  let id;
  do { id = Math.random().toString(36).slice(2, 7); } while (rooms.has(id));
  const room = {
    id, name, players: new Map(), state: 'playing',
    matchEnd: now() + MATCH_MS, resultsUntil: 0, events: []
  };
  rooms.set(id, room);
  return room;
}

function listRooms() {
  return [...rooms.values()].map(r => ({
    id: r.id, name: r.name, count: r.players.size, max: MAX_PLAYERS, state: r.state
  }));
}

function randomSpawn(room) {
  let fallback = null;
  for (let i = 0; i < 60; i++) {
    const x = (Math.random() * 2 - 1) * 34;
    const z = (Math.random() * 2 - 1) * 34;
    if (collides(x, z, 1)) continue;
    let minD = Infinity;
    for (const p of room.players.values()) {
      if (p.alive) minD = Math.min(minD, Math.hypot(p.x - x, p.z - z));
    }
    if (minD >= 10) return { x, z };
    fallback = fallback || { x, z };
  }
  return fallback || { x: 0, z: 0 };
}

function spawnPlayer(room, p) {
  const s = randomSpawn(room);
  p.x = s.x;
  p.z = s.z;
  p.hp = 100;
  p.alive = true;
  p.ammo = 12;
  p.reserve = 60;
  p.reloadEnd = 0;
  p.fireCd = 0;
}

function joinRoom(p, room, name) {
  if (room.players.size >= MAX_PLAYERS) return send(p.ws, { t: 'error', text: 'Room is full' });
  if (p.room) leaveRoom(p);
  p.name = String(name || 'Player').trim().slice(0, 16) || 'Player';
  p.room = room;
  p.kills = 0;
  p.deaths = 0;
  p.lastHit = 0;
  p.alive = false;
  room.players.set(p.id, p);
  spawnPlayer(room, p);
  send(p.ws, { t: 'joined', pid: p.id, roomId: room.id, roomName: room.name });
}

function leaveRoom(p) {
  const room = p.room;
  if (!room) return;
  room.players.delete(p.id);
  p.room = null;
  p.alive = false;
  p.input = { fwd: 0, side: 0, firing: false };
  if (room.players.size === 0) rooms.delete(room.id);
}

// ---------- Game logic ----------
function stepPlayer(p, dt) {
  let fwd = p.input.fwd, side = p.input.side;
  const len = Math.hypot(fwd, side);
  if (len > 1) { fwd /= len; side /= len; }
  const s = Math.sin(p.yaw), c = Math.cos(p.yaw);
  const speed = MOVE_SPEED * dt;
  const nx = p.x + (-s * fwd + c * side) * speed;
  if (!collides(nx, p.z, PLAYER_R)) p.x = nx;
  const nz = p.z + (-c * fwd - s * side) * speed;
  if (!collides(p.x, nz, PLAYER_R)) p.z = nz;
  p.x = clamp(p.x, -ARENA_LIMIT, ARENA_LIMIT);
  p.z = clamp(p.z, -ARENA_LIMIT, ARENA_LIMIT);
}

function startReload(p) {
  if (p.reloadEnd || p.ammo === 12 || p.reserve <= 0) return;
  p.reloadEnd = now() + RELOAD_MS;
}

function finishReload(p) {
  p.reloadEnd = 0;
  const take = Math.min(12 - p.ammo, p.reserve);
  p.ammo += take;
  p.reserve -= take;
}

function damage(room, shooter, target, amount, head) {
  target.hp -= amount;
  target.lastHit = now();
  room.events.push({ type: 'hit', shooter: shooter.id, target: target.id, head, dmg: amount });
  if (target.hp <= 0) {
    target.hp = 0;
    target.alive = false;
    target.deaths++;
    target.respawnAt = now() + RESPAWN_MS;
    shooter.kills++;
    room.events.push({
      type: 'kill', killer: shooter.id, victim: target.id,
      killerName: shooter.name, victimName: target.name
    });
  }
}

function resolveShot(room, shooter) {
  const o = { x: shooter.x, y: 1.6, z: shooter.z };
  const d = dirFromAngles(shooter.yaw, shooter.pitch);

  let maxT = 100;
  for (const ob of obstacles) {
    const t = rayBox(ob, o.x, o.y, o.z, d.x, d.y, d.z, maxT);
    if (t < maxT) maxT = t;
  }

  let hit = null;
  for (const p of room.players.values()) {
    if (p === shooter || !p.alive) continue;
    const r = rayPlayer(p, o, d, maxT);
    if (r.t < maxT) { maxT = r.t; hit = { player: p, head: !!r.head }; }
  }

  const end = { x: o.x + d.x * maxT, y: o.y + d.y * maxT, z: o.z + d.z * maxT };
  room.events.push({ type: 'shot', shooter: shooter.id, from: [o.x, o.y, o.z], to: [end.x, end.y, end.z] });

  if (hit) damage(room, shooter, hit.player, hit.head ? 100 : 34, hit.head);
}

function tryFire(room, p) {
  if (p.fireCd > 0 || p.reloadEnd) return;
  if (p.ammo <= 0) { startReload(p); return; }
  p.ammo--;
  p.fireCd = FIRE_INTERVAL;
  resolveShot(room, p);
  if (p.ammo === 0) startReload(p);
}

function restartMatch(room) {
  room.state = 'playing';
  room.matchEnd = now() + MATCH_MS;
  for (const p of room.players.values()) {
    p.kills = 0;
    p.deaths = 0;
    spawnPlayer(room, p);
  }
}

function tickRoom(room, dt) {
  const t = now();

  if (room.state === 'results') {
    if (t >= room.resultsUntil) restartMatch(room);
    return;
  }

  if (t >= room.matchEnd) {
    room.state = 'results';
    room.resultsUntil = t + RESULTS_MS;
    for (const p of room.players.values()) p.input = { fwd: 0, side: 0, firing: false };
    return;
  }

  for (const p of room.players.values()) {
    if (!p.alive) {
      if (t >= p.respawnAt) spawnPlayer(room, p);
      continue;
    }
    if (p.hp < 100 && t - p.lastHit > 4000) p.hp = Math.min(100, p.hp + 15 * dt);
    p.fireCd -= dt;
    if (p.reloadEnd && t >= p.reloadEnd) finishReload(p);
    stepPlayer(p, dt);
    if (p.input.firing) tryFire(room, p);
  }
}

function broadcast(room) {
  const t = now();
  const players = [...room.players.values()].map(p => ({
    id: p.id, name: p.name, x: p.x, z: p.z, yaw: p.yaw, pitch: p.pitch,
    hp: Math.ceil(p.hp), alive: p.alive, ammo: p.ammo, reserve: p.reserve,
    reloading: !!p.reloadEnd, kills: p.kills, deaths: p.deaths,
    respawnIn: p.alive ? 0 : Math.max(0, p.respawnAt - t)
  }));
  const timeLeft = room.state === 'playing'
    ? Math.max(0, room.matchEnd - t)
    : Math.max(0, room.resultsUntil - t);
  const msg = JSON.stringify({ t: 'state', state: room.state, timeLeft, players, events: room.events });
  room.events = [];
  for (const p of room.players.values()) {
    if (p.ws.readyState === 1) p.ws.send(msg);
  }
}

function send(ws, obj) {
  if (ws.readyState === 1) ws.send(JSON.stringify(obj));
}

// ---------- HTTP + WebSocket ----------
const server = http.createServer((req, res) => {
  if (req.url === '/' || req.url === '/index.html') {
    fs.readFile(path.join(__dirname, 'index.html'), (err, data) => {
      if (err) { res.writeHead(500); return res.end('index.html not found'); }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
      res.end(data);
    });
  } else {
    res.writeHead(404);
    res.end('Not found');
  }
});

const wss = new WebSocketServer({ server });
let pidCounter = 1;

wss.on('connection', ws => {
  const p = makePlayer('p' + pidCounter++, ws);
  send(ws, { t: 'hello', pid: p.id });

  ws.on('message', raw => {
    let msg;
    try { msg = JSON.parse(raw.toString()); } catch { return; }

    switch (msg.t) {
      case 'list':
        send(ws, { t: 'rooms', rooms: listRooms() });
        break;

      case 'create': {
        const room = createRoom(String(msg.roomName || 'Arena').slice(0, 24));
        joinRoom(p, room, msg.name);
        break;
      }

      case 'join': {
        const room = rooms.get(msg.roomId);
        if (!room) return send(ws, { t: 'error', text: 'Room not found' });
        joinRoom(p, room, msg.name);
        break;
      }

      case 'input':
        if (!p.room) break;
        p.input = {
          fwd: clamp(Number(msg.fwd) || 0, -1, 1),
          side: clamp(Number(msg.side) || 0, -1, 1),
          firing: !!msg.firing
        };
        if (Number.isFinite(msg.yaw)) p.yaw = msg.yaw;
        if (Number.isFinite(msg.pitch)) p.pitch = clamp(msg.pitch, -1.4, 1.4);
        break;

      case 'reload':
        if (p.room && p.alive) startReload(p);
        break;

      case 'leave':
        leaveRoom(p);
        send(ws, { t: 'left' });
        break;
    }
  });

  ws.on('close', () => leaveRoom(p));
  ws.on('error', () => {});
});

// ---------- Loops ----------
setInterval(() => {
  const dt = 1 / SIM_HZ;
  for (const room of rooms.values()) tickRoom(room, dt);
}, 1000 / SIM_HZ);

setInterval(() => {
  for (const room of rooms.values()) broadcast(room);
}, 1000 / BROADCAST_HZ);

server.listen(PORT, () => {
  console.log(`Arena server running on port ${PORT}`);
  console.log(`Open http://localhost:${PORT} here, or http://<your-PC-IP>:${PORT} on your phone (same Wi-Fi).`);
});