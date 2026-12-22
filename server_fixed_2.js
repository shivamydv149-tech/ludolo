const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const app = express();
const server = http.createServer(app);
const io = new Server(server, { cors: { origin: '*' } });

app.use(express.json({ limit: '6mb' }));

const PORT = process.env.PORT || 3000;
const DB_FILE = path.join(__dirname, 'data.json');
const UPLOADS_DIR = path.join(__dirname, 'uploads');

if (!fs.existsSync(UPLOADS_DIR)) {
  fs.mkdirSync(UPLOADS_DIR, { recursive: true });
}
app.use('/uploads', express.static(UPLOADS_DIR));

const ADMIN_USER = process.env.ADMIN_USER || 'admin';
const ADMIN_PASS = process.env.ADMIN_PASS || 'ludolona123';
const ADMIN_TOKEN_TTL_MS = 24 * 60 * 60 * 1000; // 24 hours
const adminSessions = new Map(); // token -> expiresAt
const settlingMatches = new Set();

const ENTRY_TIERS = [10, 20, 50, 100, 200, 300, 500, 1000, 1500, 2000, 2500, 3000, 5000];
const HOME_BONUS_PER_GOTI = 56;
const MAX_TURNS_25 = 25;
const FIVE_MIN_MS = 5 * 60 * 1000;
const MATCHMAKING_TIMEOUT_MS = 60 * 1000;
const STALE_MATCH_MS = 30 * 60 * 1000;
const VALID_MODES = ['classic_4goti', '25_turn', '5_minute'];

const MODE_META = {
  '5_minute': {
    label: '5 Minute Mode',
    openGotis: 4,
    maxSkips: 3,
    skipMs: 15 * 1000,
    maxTurns: null,
    durationMs: FIVE_MIN_MS,
    drawRefunds: true
  },
  '25_turn': {
    label: '25 Turn Mode',
    openGotis: 4,
    maxSkips: 3,
    skipMs: 15 * 1000,
    maxTurns: MAX_TURNS_25,
    durationMs: null,
    drawRefunds: true
  },
  classic_4goti: {
    label: 'Classic Ludo',
    openGotis: 2,
    maxSkips: 1,
    skipMs: 15 * 1000,
    maxTurns: null,
    durationMs: null,
    drawRefunds: false
  }
};

const defaultData = {
  settings: {
    minDeposit: 20,
    maxDeposit: 100000,
    minWithdraw: 100,
    maxWithdraw: 5000,
    winnerPercent: 95,
    commissionPercent: 5,
    referralPercent: 2,
    upiId: 'ludolona@upi',
    qrImage: '',
    telegramUrl: 'https://t.me/ludolona_help'
  },
  users: [],
  deposits: [],
  withdrawals: [],
  matches: [],
  passwordRequests: [],
  referralLogs: []
};

// ---------- PASSWORD HASHING (SCRYPT) ----------
function hashPassword(password) {
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync(String(password), salt, 64).toString('hex');
  return `${salt}:${hash}`;
}

function verifyPassword(password, stored) {
  if (!stored || typeof stored !== 'string') return false;
  if (!stored.includes(':')) {
    // Legacy plain-text fallback
    return password === stored;
  }
  const [salt, keyHex] = stored.split(':');
  const derived = crypto.scryptSync(String(password), salt, 64);
  const keyBuf = Buffer.from(keyHex, 'hex');
  if (derived.length !== keyBuf.length) return false;
  return crypto.timingSafeEqual(derived, keyBuf);
}

// ---------- SAFE FILE DB + WRITE LOCK ----------
let dbWriteQueue = Promise.resolve();

function readDB() {
  if (!fs.existsSync(DB_FILE)) {
    fs.writeFileSync(DB_FILE, JSON.stringify(defaultData, null, 2));
  }
  const parsed = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
  const base = JSON.parse(JSON.stringify(defaultData));
  return {
    ...base,
    ...parsed,
    referralLogs: Array.isArray(parsed.referralLogs) ? parsed.referralLogs : [],
    settings: { ...base.settings, ...(parsed.settings || {}) }
  };
}

function writeDB(data) {
  // Atomic temp-file write + serialized queue to prevent corruption under concurrency
  const serialized = JSON.stringify(data, null, 2);
  dbWriteQueue = dbWriteQueue
    .then(() => {
      const tmpFile = `${DB_FILE}.tmp`;
      fs.writeFileSync(tmpFile, serialized);
      fs.renameSync(tmpFile, DB_FILE);
    })
    .catch((err) => {
      console.error('DB write error:', err);
    });
  return dbWriteQueue;
}

const safeUser = ({ password, ...rest }) => rest;

function newId(prefix) {
  return prefix + Date.now().toString(36).toUpperCase() + crypto.randomBytes(3).toString('hex').toUpperCase();
}

function genReferralCode(db) {
  for (let i = 0; i < 50; i++) {
    const code = 'LL' + Math.floor(1000 + Math.random() * 9000);
    if (!db.users.some(u => u.referralCode === code)) return code;
  }
  return 'LL' + crypto.randomBytes(3).toString('hex').toUpperCase();
}

// Next player to move. In 25_turn mode a player who finished all turns is skipped.
function pickNextTurn(match, userId, oppId) {
  if (!oppId) return userId;
  if (match.mode === '25_turn' && (match.scores?.[oppId]?.turnsPlayed || 0) >= MAX_TURNS_25) return userId;
  return oppId;
}

function publicSettings(settings) {
  return { ...(settings || {}) };
}

function saveBase64Image(input, prefix) {
  if (!input || typeof input !== 'string') return '';
  if (!input.startsWith('data:image/')) return input.trim();
  const match = input.match(/^data:image\/(png|jpeg|jpg|webp|gif);base64,(.+)$/);
  if (!match) return '';
  const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
  const fileName = `${prefix}-${Date.now()}-${crypto.randomBytes(4).toString('hex')}.${ext}`;
  fs.writeFileSync(path.join(UPLOADS_DIR, fileName), Buffer.from(match[2], 'base64'));
  return `/uploads/${fileName}`;
}

function calculateScore(stepsMoved = 0, gotisHome = 0) {
  const steps = Math.max(0, Number(stepsMoved) || 0);
  const homes = Math.max(0, Math.min(4, Number(gotisHome) || 0));
  return steps * 1 + homes * HOME_BONUS_PER_GOTI;
}

function recalcBalance(user) {
  user.depositBalance = Number(user.depositBalance || 0);
  user.winningBalance = Number(user.winningBalance || 0);
  user.lockedBalance = Number(user.lockedBalance || 0);
  user.referralEarnings = Number(user.referralEarnings || 0);
  user.balance = user.depositBalance + user.winningBalance + user.referralEarnings;
}

function withNow(match) {
  return { ...match, serverNow: Date.now() };
}

function sanitizeMatchForPublicList(m) {
  // Hide private room codes from public list
  if (m.isPrivate) return null;
  return withNow(m);
}

function emitMatchUpdate(match) {
  io.to(`match:${match.id}`).emit('match:update', withNow(match));
  if (!match.isPrivate) {
    io.emit('matches:mode', { mode: match.mode, match: withNow(match) });
  }
}

function getModeCfg(mode) {
  return MODE_META[mode] || MODE_META['5_minute'];
}

function resetTurnTimer(match, userId) {
  const cfg = getModeCfg(match.mode);
  match.turnDeadlines = match.turnDeadlines || {};
  match.turnDeadlines[userId] = Date.now() + cfg.skipMs;
}

function initTimers(match) {
  const cfg = getModeCfg(match.mode);
  match.skips = { [match.creatorId]: 0, [match.joinerId]: 0 };
  match.consecutiveSixes = { [match.creatorId]: 0, [match.joinerId]: 0 };
  match.turnDeadlines = {};
  const startAt = Date.now() + 3000;
  match.turnDeadlines[match.creatorId] = startAt + cfg.skipMs;
  match.turnDeadlines[match.joinerId] = startAt + cfg.skipMs;
  initBoard(match);
  syncScores(match);
}

function creditReferralWinCommission(db, winner, prize, matchId) {
  if (!winner || !winner.referredBy || winner.referredBy === winner.referralCode) return;
  const referrer = db.users.find(u => u.referralCode === winner.referredBy);
  if (!referrer || referrer.id === winner.id) return;
  const pct = Number(db.settings.referralPercent || 2);
  const commission = Math.floor((prize * pct) / 100);
  if (commission <= 0) return;
  referrer.referralEarnings = (referrer.referralEarnings || 0) + commission;
  recalcBalance(referrer);
  db.referralLogs.unshift({
    id: 'R' + Date.now() + Math.floor(Math.random() * 100),
    type: 'match_win',
    referrerId: referrer.id,
    referrerName: referrer.name,
    fromUserId: winner.id,
    fromUserName: winner.name,
    matchId,
    amount: commission,
    createdAt: new Date().toISOString()
  });
}

function applySkip(db, match, userId) {
  const cfg = getModeCfg(match.mode);
  match.pending = null;
  match.skips = match.skips || {};
  match.scores = match.scores || {};
  match.consecutiveSixes = match.consecutiveSixes || {};
  match.skips[userId] = (match.skips[userId] || 0) + 1;
  match.consecutiveSixes[userId] = 0;

  if (match.mode === 'classic_4goti' && match.joinerId) {
    const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;
    return forfeitMatch(db, match, userId, 'classic_skip', oppId);
  }

  const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  if (match.mode === '25_turn') {
    prev.turnsPlayed = Math.min(MAX_TURNS_25, (prev.turnsPlayed || 0) + 1);
  }
  match.scores[userId] = prev;

  const oppId = userId === match.creatorId ? match.joinerId : match.creatorId;
  match.currentTurnUserId = pickNextTurn(match, userId, oppId);
  resetTurnTimer(match, match.currentTurnUserId || userId);

  if (match.skips[userId] >= cfg.maxSkips && match.joinerId) {
    return forfeitMatch(db, match, userId, 'skips', oppId);
  }
  return null;
}

function settleIfTurnsDone(db, match) {
  if (match.status !== 'active' || match.mode !== '25_turn') return null;
  const c = match.scores?.[match.creatorId]?.turnsPlayed || 0;
  const j = match.scores?.[match.joinerId]?.turnsPlayed || 0;
  if (c >= MAX_TURNS_25 && j >= MAX_TURNS_25) {
    return settleMatchAutomatic(db, match);
  }
  return null;
}

function forfeitMatch(db, match, leaverId, reason, forcedWinnerId = null) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const winnerId = forcedWinnerId || (leaverId === match.creatorId ? match.joinerId : match.creatorId);
    const winner = db.users.find(u => u.id === winnerId);
    if (!winner) return null;
    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    winner.winningBalance = (winner.winningBalance || 0) + prize;
    recalcBalance(winner);
    creditReferralWinCommission(db, winner, prize, match.id);

    match.status = 'completed';
    match.winnerId = winnerId;
    match.loserId = winnerId === match.creatorId ? match.joinerId : match.creatorId;
    match.winnerPrize = prize;
    match.leftBy = leaverId;
    match.leaveReason = reason;
    match.settledAt = new Date().toISOString();
    return { outcome: 'forfeit', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function processTurnTimeouts(db, match) {
  if (match.status !== 'active' || !match.turnDeadlines) return false;
  const now = Date.now();
  const activeUid = match.currentTurnUserId || match.creatorId;
  if (match.pending && match.pending.userId === activeUid) {
    // Rolled but did not choose a goti in time: move one automatically (not counted as a skip)
    const dl = match.turnDeadlines[activeUid];
    if (!dl || now < dl) return false;
    performPendingMove(db, match, chooseAutoMove(match, activeUid));
    checkSettle(db, match);
    return true;
  }
  const sc = match.scores?.[activeUid] || { turnsPlayed: 0 };
  if (match.mode === '25_turn' && sc.turnsPlayed >= MAX_TURNS_25) return false;
  const deadline = match.turnDeadlines[activeUid];
  if (!deadline || now < deadline) return false;
  const res = applySkip(db, match, activeUid);
  if (!res && match.status === 'active') settleIfTurnsDone(db, match);
  return true;
}

function settleMatchAutomatic(db, match) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const creator = db.users.find(u => u.id === match.creatorId);
    const joiner = db.users.find(u => u.id === match.joinerId);
    if (!creator || !joiner) return null;

    const cfg = getModeCfg(match.mode);
    const scores = match.scores || {};
    const cScore = scores[match.creatorId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const jScore = scores[match.joinerId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };

    let winnerId = null;
    if (match.mode === 'classic_4goti') {
      if (cScore.gotisHome >= cfg.openGotis && jScore.gotisHome < cfg.openGotis) winnerId = match.creatorId;
      else if (jScore.gotisHome >= cfg.openGotis && cScore.gotisHome < cfg.openGotis) winnerId = match.joinerId;
      else if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    } else {
      if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    }

    // Draw refunds entry fee in 5_minute & 25_turn
    if (!winnerId && cfg.drawRefunds) {
      creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
      joiner.depositBalance = (joiner.depositBalance || 0) + match.entryFee;
      recalcBalance(creator);
      recalcBalance(joiner);
      match.status = 'refunded_draw';
      match.winnerId = null;
      match.loserId = null;
      match.settledAt = new Date().toISOString();
      return { outcome: 'draw', refunded: match.entryFee };
    }

    if (!winnerId) winnerId = cScore.totalScore >= jScore.totalScore ? creator.id : joiner.id;

    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    const winner = winnerId === creator.id ? creator : joiner;
    const loser = winnerId === creator.id ? joiner : creator;
    winner.winningBalance = (winner.winningBalance || 0) + prize;
    recalcBalance(winner);
    creditReferralWinCommission(db, winner, prize, match.id);

    match.status = 'completed';
    match.winnerId = winner.id;
    match.loserId = loser.id;
    match.winnerPrize = prize;
    match.settledAt = new Date().toISOString();
    return { outcome: 'win', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function expireOpenMatches(db) {
  const expired = [];
  const now = Date.now();
  for (const match of db.matches) {
    if (match.status === 'open' && match.createdAt) {
      if (now - new Date(match.createdAt).getTime() >= MATCHMAKING_TIMEOUT_MS) {
        const creator = db.users.find(u => u.id === match.creatorId);
        if (creator) {
          creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
          recalcBalance(creator);
        }
        match.status = 'expired_refunded';
        match.settledAt = new Date().toISOString();
        expired.push(match);
      }
    }
  }
  return expired;
}

function requireAdmin(req, res, next) {
  const token = req.headers['x-admin-token'];
  if (!token || !adminSessions.has(token)) {
    return res.status(401).json({ error: 'Admin login required' });
  }
  const expiresAt = adminSessions.get(token);
  if (Date.now() > expiresAt) {
    adminSessions.delete(token);
    return res.status(401).json({ error: 'Admin session expired' });
  }
  next();
}

function deductForEntry(user, fee) {
  recalcBalance(user);
  const dep = user.depositBalance;
  const win = user.winningBalance;
  if (dep + win < fee) return false;
  let rem = fee;
  const fromDep = Math.min(dep, rem);
  user.depositBalance = dep - fromDep;
  rem -= fromDep;
  if (rem > 0) user.winningBalance = win - rem;
  recalcBalance(user);
  return true;
}

// ---------- LUDO BOARD ENGINE (server-authoritative) ----------
// Track: 52 shared cells (global index 0..51). Each goti has a "rel" position:
//   0..50 = main track (relative to the player's own start), 51..55 = home column, 56 = HOME.
// Seat A (creator) starts at global 39 (blue, bottom-left), seat B (joiner) at global 13 (green, top-right).
const LAST_REL = 56;
const TRACK_LEN = 52;
const SEAT_START = { A: 39, B: 13 };
const SAFE_CELLS = new Set([0, 8, 13, 21, 26, 34, 39, 47]); // start squares + star squares: no capture here

function seatOf(match, userId) { return userId === match.creatorId ? 'A' : 'B'; }
function otherPlayer(match, userId) { return userId === match.creatorId ? match.joinerId : match.creatorId; }
function globalCell(seat, rel) { return rel <= 50 ? (SEAT_START[seat] + rel) % TRACK_LEN : null; }

function initBoard(match) {
  const cfg = getModeCfg(match.mode);
  match.tokens = {
    [match.creatorId]: Array(cfg.openGotis).fill(0),
    [match.joinerId]: Array(cfg.openGotis).fill(0)
  };
  match.pending = null;
  match.lastMove = null;
}

function syncScores(match) {
  match.scores = match.scores || {};
  for (const uid of [match.creatorId, match.joinerId]) {
    if (!uid) continue;
    const arr = (match.tokens && match.tokens[uid]) || [];
    const prev = match.scores[uid] || {};
    const stepsMoved = arr.reduce((a, r) => a + r, 0);
    const gotisHome = arr.filter(r => r === LAST_REL).length;
    match.scores[uid] = {
      stepsMoved,
      gotisHome,
      turnsPlayed: prev.turnsPlayed || 0,
      totalScore: calculateScore(stepsMoved, gotisHome)
    };
  }
}

function movableTokens(match, userId, dice) {
  const arr = (match.tokens && match.tokens[userId]) || [];
  const out = [];
  arr.forEach((rel, i) => { if (rel + dice <= LAST_REL) out.push(i); });
  return out;
}

// Opponent gotis sitting on the cell where `userId` would land with relative position `to`
function opponentsOnCell(match, userId, to) {
  if (to > 50) return [];
  const g = globalCell(seatOf(match, userId), to);
  if (SAFE_CELLS.has(g)) return [];
  const oppId = otherPlayer(match, userId);
  const oppSeat = seatOf(match, oppId);
  const found = [];
  ((match.tokens && match.tokens[oppId]) || []).forEach((r, i) => {
    if (r <= 50 && globalCell(oppSeat, r) === g) found.push(i);
  });
  return found;
}

// RULE: a goti is captured only if it is ALONE on the cell. If the opponent has 2+ gotis together
// (a block) the mover just shares the cell and nobody is cut until they separate.
function applyMove(match, userId, idx, dice) {
  const arr = match.tokens[userId];
  const from = arr[idx];
  const to = from + dice;
  arr[idx] = to;
  const res = { tokenIndex: idx, from, to, captured: 0, home: to === LAST_REL, blocked: false };
  const here = opponentsOnCell(match, userId, to);
  if (here.length === 1) {
    match.tokens[otherPlayer(match, userId)][here[0]] = 0;
    res.captured = 1;
    res.capturedIndex = here[0];
  } else if (here.length > 1) {
    res.blocked = true;
  }
  return res;
}

function endOfAction(match, userId, extra) {
  const oppId = otherPlayer(match, userId);
  if (match.mode === '25_turn' && !extra) {
    const sc = match.scores[userId];
    sc.turnsPlayed = Math.min(MAX_TURNS_25, (sc.turnsPlayed || 0) + 1);
  }
  if (!extra) match.currentTurnUserId = pickNextTurn(match, userId, oppId);
  resetTurnTimer(match, match.currentTurnUserId || userId);
}

function performPendingMove(db, match, idx) {
  const p = match.pending;
  const userId = p.userId;
  match.pending = null;
  const res = applyMove(match, userId, idx, p.dice);
  match.lastMove = { userId, ...res, dice: p.dice, at: Date.now() };
  syncScores(match);
  endOfAction(match, userId, p.dice === 6 || !!res.captured || res.home);
  return res;
}

function chooseAutoMove(match, userId) {
  const p = match.pending;
  const arr = match.tokens[userId];
  let best = p.movable[0], bestScore = -1;
  for (const i of p.movable) {
    const to = arr[i] + p.dice;
    let s = to;
    if (to === LAST_REL) s += 50;
    if (opponentsOnCell(match, userId, to).length === 1) s += 100;
    if (s > bestScore) { bestScore = s; best = i; }
  }
  return best;
}

function checkSettle(db, match) {
  if (!match || match.status !== 'active') return null;
  const cfg = getModeCfg(match.mode);
  const sc = match.scores || {};
  const c = sc[match.creatorId] || {};
  const j = sc[match.joinerId] || {};
  const need = cfg.openGotis;
  const elapsed = match.startedAt ? Date.now() - new Date(match.startedAt).getTime() : 0;
  if (
    (c.gotisHome || 0) >= need || (j.gotisHome || 0) >= need ||
    (match.mode === '25_turn' && (c.turnsPlayed || 0) >= MAX_TURNS_25 && (j.turnsPlayed || 0) >= MAX_TURNS_25) ||
    (match.mode === '5_minute' && elapsed >= FIVE_MIN_MS)
  ) {
    return settleMatchAutomatic(db, match);
  }
  return null;
}

// ---------- SOCKET.IO ----------
io.on('connection', (socket) => {
  socket.on('match:join_room', (matchId) => {
    if (!matchId) return;
    socket.join(`match:${matchId}`);
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (match) socket.emit('match:update', withNow(match));
  });

  socket.on('match:skip', (payload = {}, cb) => {
    const { matchId, userId } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });
    if (match.pending) return cb && cb({ error: 'Pehle goti chalo' });
    const cfg = getModeCfg(match.mode);
    if ((match.skips?.[userId] || 0) >= cfg.maxSkips) return cb && cb({ error: 'Skip limit khatam ho gayi' });

    const forfeitRes = applySkip(db, match, userId);
    const settlement = forfeitRes || settleIfTurnsDone(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });

  // Dice roll (server side). If more than one goti can move the player must pick one with match:move.
  socket.on('match:roll', (payload = {}, cb) => {
    const { matchId, userId } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });
    if ((match.currentTurnUserId || match.creatorId) !== userId) {
      return cb && cb({ error: 'Abhi aapka turn nahi hai' });
    }
    if (match.pending) return cb && cb({ error: 'Pehle goti chalo' });

    if (match.mode === '5_minute' && match.startedAt && Date.now() - new Date(match.startedAt).getTime() >= FIVE_MIN_MS) {
      const settlement = settleMatchAutomatic(db, match);
      writeDB(db);
      emitMatchUpdate(match);
      return cb && cb({ error: 'Match ka time khatam ho gaya', match: withNow(match), settlement });
    }
    if (match.mode === '25_turn' && (match.scores?.[userId]?.turnsPlayed || 0) >= MAX_TURNS_25) {
      return cb && cb({ error: 'Aapke 25 turn poore ho chuke hain' });
    }

    match.consecutiveSixes = match.consecutiveSixes || {};
    if (!match.tokens) initBoard(match);
    syncScores(match);

    const diceValue = Math.floor(Math.random() * 6) + 1;
    let turnCancelled = false;
    if (diceValue === 6) {
      match.consecutiveSixes[userId] = (match.consecutiveSixes[userId] || 0) + 1;
      if (match.consecutiveSixes[userId] >= 3) {
        turnCancelled = true;
        match.consecutiveSixes[userId] = 0;
      }
    } else {
      match.consecutiveSixes[userId] = 0;
    }
    const bonusTurn = diceValue === 6 && !turnCancelled;
    match.lastRoll = { userId, diceValue, turnCancelled, bonusTurn, at: Date.now() };

    let move = null;
    if (turnCancelled) {
      endOfAction(match, userId, false);
    } else {
      const movable = movableTokens(match, userId, diceValue);
      if (movable.length === 0) {
        endOfAction(match, userId, bonusTurn);
      } else {
        const arr = match.tokens[userId];
        const allSame = movable.every(i => arr[i] === arr[movable[0]]);
        match.pending = { userId, dice: diceValue, movable, at: Date.now() };
        if (allSame) {
          move = performPendingMove(db, match, movable[0]); // identical gotis: no need to ask
        }
        // Keep the existing 15s turn timer running until the player moves a goti
      }
    }

    syncScores(match);
    const settlement = checkSettle(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, diceValue, turnCancelled, bonusTurn, move, pending: match.pending, match: withNow(match), settlement });
  });

  // Player chooses which goti to move after rolling
  socket.on('match:move', (payload = {}, cb) => {
    const { matchId, userId, tokenIndex } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });
    const p = match.pending;
    if (!p || p.userId !== userId) return cb && cb({ error: 'Abhi goti chalane ka turn nahi hai' });
    const idx = Number(tokenIndex);
    if (!Number.isInteger(idx) || !p.movable.includes(idx) || (match.tokens[userId][idx] + p.dice) > LAST_REL) return cb && cb({ error: 'Ye goti nahi chal sakti' });

    const move = performPendingMove(db, match, idx);
    const settlement = checkSettle(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, move, match: withNow(match), settlement });
  });
});

// ---------- USER APIs ----------
app.get('/api/settings', (req, res) => res.json(publicSettings(readDB().settings)));

app.post('/api/register', (req, res) => {
  const { name, phone, password, referralCode } = req.body || {};
  if (!name || !phone || !password) return res.status(400).json({ error: 'Name, mobile aur password zaroori hai' });
  const db = readDB();
  const cleanPhone = String(phone).trim();
  if (db.users.some(u => u.phone === cleanPhone)) return res.status(400).json({ error: 'Ye mobile number pehle se registered hai' });
  const refCode = (referralCode || '').trim().toUpperCase();
  const validRef = refCode && db.users.some(u => u.referralCode === refCode) ? refCode : null;

  const user = {
    id: newId('U'),
    name: String(name).trim(),
    phone: cleanPhone,
    password: hashPassword(password),
    avatar: '',
    depositBalance: 10,
    winningBalance: 0,
    lockedBalance: 0,
    referralEarnings: 0,
    balance: 10,
    referralCode: genReferralCode(db),
    referredBy: validRef,
    blocked: false
  };
  db.users.push(user);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/login', (req, res) => {
  const { phone, password } = req.body || {};
  const db = readDB();
  const user = db.users.find(u => u.phone === String(phone || '').trim());
  if (!user || !verifyPassword(password || '', user.password)) {
    return res.status(401).json({ error: 'Galat mobile number ya password' });
  }
  if (user.blocked) return res.status(403).json({ error: 'Account admin ne block kiya hai' });
  if (!String(user.password).includes(':')) { user.password = hashPassword(password); writeDB(db); } // upgrade legacy plain-text password
  recalcBalance(user);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/forgot-password', (req, res) => {
  const { phone, note } = req.body || {};
  const cleanPhone = String(phone || '').trim();
  if (!cleanPhone) return res.status(400).json({ error: 'Mobile number dalein' });
  const db = readDB();
  const reqItem = { id: newId('P'), phone: cleanPhone, note: String(note || '').trim(), status: 'pending', createdAt: new Date().toISOString() };
  db.passwordRequests.unshift(reqItem);
  writeDB(db);
  res.json({ success: true, request: reqItem, telegramUrl: db.settings.telegramUrl });
});

app.get('/api/user/:id', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  recalcBalance(user);
  const referralsCount = db.users.filter(u => u.referredBy === user.referralCode).length;
  const activeMatch = db.matches.find(
    m => (m.status === 'open' || m.status === 'active') && (m.creatorId === user.id || m.joinerId === user.id)
  );
  res.json({ ...safeUser(user), referralsCount, activeMatchId: activeMatch ? activeMatch.id : null });
});

app.post('/api/user/:id/profile', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (typeof req.body.name === 'string' && req.body.name.trim()) user.name = req.body.name.trim();
  if (typeof req.body.avatar === 'string' && req.body.avatar) user.avatar = saveBase64Image(req.body.avatar, `avatar-${user.id}`);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.get('/api/user/:id/history', (req, res) => {
  const db = readDB();
  const uid = req.params.id;
  res.json({
    deposits: db.deposits.filter(d => d.userId === uid),
    withdrawals: db.withdrawals.filter(w => w.userId === uid),
    games: db.matches.filter(m => m.creatorId === uid || m.joinerId === uid),
    referrals: (db.referralLogs || []).filter(r => r.referrerId === uid)
  });
});

app.post('/api/wallet/convert', (req, res) => {
  const { userId, amount } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const amt = Number(amount);
  if (!Number.isFinite(amt) || amt <= 0) return res.status(400).json({ error: 'Sahi amount dalein' });
  if ((user.winningBalance || 0) < amt) return res.status(400).json({ error: 'Winning cash kam hai' });
  user.winningBalance -= amt;
  user.depositBalance = (user.depositBalance || 0) + amt;
  recalcBalance(user);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/wallet/redeem-referral', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const refAmt = Number(user.referralEarnings || 0);
  if (refAmt <= 0) return res.status(400).json({ error: 'Redeem karne ke liye referral balance nahi hai' });
  user.referralEarnings = 0;
  user.depositBalance = (user.depositBalance || 0) + refAmt;
  recalcBalance(user);
  writeDB(db);
  res.json({ success: true, redeemed: refAmt, user: safeUser(user) });
});

app.post('/api/deposits', (req, res) => {
  const { userId, amount, utr, orderId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUtr = String(utr || '').trim().toUpperCase();
  if (!Number.isFinite(numAmount) || numAmount < 20 || numAmount > 100000) {
    return res.status(400).json({ error: 'Deposit ₹20 se ₹1,00,000 ke beech hona chahiye' });
  }
  if (!cleanUtr || cleanUtr.length < 6) return res.status(400).json({ error: 'Sahi UTR dalein' });
  if (db.deposits.some(d => d.utr === cleanUtr)) return res.status(400).json({ error: 'Ye UTR pehle hi use ho chuka hai' });
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (user.blocked) return res.status(403).json({ error: 'Account inactive' });

  const dep = {
    id: newId('D'),
    orderId: orderId || ('TXN' + crypto.randomBytes(4).toString('hex').toUpperCase()),
    userId, name: user.name, phone: user.phone, amount: numAmount, utr: cleanUtr,
    status: 'pending', rejectReason: '', createdAt: new Date().toISOString()
  };
  db.deposits.unshift(dep);
  writeDB(db);
  res.json({ success: true, deposit: dep });
});

app.post('/api/withdrawals', (req, res) => {
  const { userId, amount, upiId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUpi = String(upiId || '').trim();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (user.blocked) return res.status(403).json({ error: 'Account inactive' });
  if (!Number.isFinite(numAmount) || numAmount < db.settings.minWithdraw || numAmount > db.settings.maxWithdraw) {
    return res.status(400).json({ error: `Withdrawal ₹${db.settings.minWithdraw} se ₹${db.settings.maxWithdraw} ke beech hona chahiye` });
  }
  if (!cleanUpi || !cleanUpi.includes('@')) return res.status(400).json({ error: 'Sahi UPI ID dalein' });
  if ((user.winningBalance || 0) < numAmount) return res.status(400).json({ error: 'Winning Cash mein paryapt balance nahi hai' });

  user.winningBalance -= numAmount;
  user.lockedBalance = (user.lockedBalance || 0) + numAmount;
  recalcBalance(user);
  const wd = {
    id: newId('W'), userId, name: user.name, phone: user.phone,
    amount: numAmount, upiId: cleanUpi, status: 'pending', rejectReason: '', createdAt: new Date().toISOString()
  };
  db.withdrawals.unshift(wd);
  writeDB(db);
  res.json({ success: true, withdrawal: wd, balance: user.balance, lockedBalance: user.lockedBalance });
});

app.get('/api/matches', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const mode = req.query.mode;
  const list = db.matches
    .filter(m => (!mode || m.mode === mode) && !m.isPrivate && m.status === 'open')
    .map(sanitizeMatchForPublicList)
    .filter(Boolean);
  res.json(list);
});

app.get('/api/matches/stats', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const mode = req.query.mode;
  const stats = {};
  for (const t of ENTRY_TIERS) stats[t] = { playing: 0, waiting: 0 };
  for (const m of db.matches) {
    if (mode && m.mode !== mode) continue;
    if (m.isPrivate) continue;
    if (!stats[m.entryFee]) stats[m.entryFee] = { playing: 0, waiting: 0 };
    if (m.status === 'active') stats[m.entryFee].playing += 2;
    else if (m.status === 'open') stats[m.entryFee].waiting += 1;
  }
  res.json(stats);
});

app.get('/api/matches/:id', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  res.json({ match: withNow(match) });
});

app.post('/api/matches', (req, res) => {
  const { userId, mode, entryFee, roomCode } = req.body;
  if (!VALID_MODES.includes(mode)) return res.status(400).json({ error: 'Invalid game mode' });
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }

  const fee = Number(entryFee);
  if (!ENTRY_TIERS.includes(fee)) return res.status(400).json({ error: 'Invalid entry tier' });
  const user = db.users.find(u => u.id === userId);
  if (!user || user.blocked) return res.status(403).json({ error: 'Account inactive' });
  const cleanCode = String(roomCode || '').trim().toUpperCase();
  const isPrivate = cleanCode.length > 0;
  if (isPrivate && db.matches.some(m => m.status === 'open' && m.roomCode === cleanCode)) {
    return res.status(400).json({ error: 'Ye room code pehle se active hai' });
  }
  if (!deductForEntry(user, fee)) return res.status(400).json({ error: 'Balance kam hai' });

  const pool = fee * 2;
  const winnerPrize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const cfg = getModeCfg(mode);
  const match = {
    id: newId('M'), mode, openGotis: cfg.openGotis, entryFee: fee, pool, winnerPrize,
    roomCode: cleanCode, isPrivate,
    creatorId: userId, creatorName: user.name, creatorAvatar: user.avatar || '',
    joinerId: null, joinerName: null, joinerAvatar: '',
    currentTurnUserId: userId,
    status: 'open', winnerId: null, loserId: null, startedAt: null,
    scores: { [userId]: { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 } },
    consecutiveSixes: { [userId]: 0 },
    createdAt: new Date().toISOString()
  };
  db.matches.unshift(match);
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

// Private room join strictly by exact roomCode
app.post('/api/matches/join-by-code', (req, res) => {
  const { userId, roomCode } = req.body;
  const cleanCode = String(roomCode || '').trim().toUpperCase();
  if (!cleanCode) return res.status(400).json({ error: 'Room code dalein' });

  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }

  const match = db.matches.find(m => m.status === 'open' && m.isPrivate && m.roomCode === cleanCode);
  if (!match) return res.status(404).json({ error: 'Is room code ka koi open match nahi mila' });
  if (match.creatorId === userId) return res.status(400).json({ error: 'Aap apna hi room join nahi kar sakte' });

  const user = db.users.find(u => u.id === userId);
  if (!user || user.blocked || !deductForEntry(user, match.entryFee)) {
    return res.status(400).json({ error: 'Balance kam hai' });
  }

  match.joinerId = userId;
  match.joinerName = user.name;
  match.joinerAvatar = user.avatar || '';
  match.status = 'active';
  match.startedAt = new Date().toISOString();
  match.currentTurnUserId = match.creatorId;
  match.scores = match.scores || {};
  match.scores[userId] = { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  initTimers(match);
  writeDB(db);

  io.to(`match:${match.id}`).emit('match:countdown', { matchId: match.id, seconds: 3 });
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/join', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }

  const match = db.matches.find(m => m.id === req.params.id);
  const user = db.users.find(u => u.id === userId);
  if (!match || match.status !== 'open' || match.creatorId === userId) return res.status(400).json({ error: 'Match join nahi ho sakta' });
  if (match.isPrivate) return res.status(403).json({ error: 'Ye private room hai — sirf exact room code se join hoga' });
  if (!user || user.blocked || !deductForEntry(user, match.entryFee)) return res.status(400).json({ error: 'Balance kam hai' });

  match.joinerId = userId;
  match.joinerName = user.name;
  match.joinerAvatar = user.avatar || '';
  match.status = 'active';
  match.startedAt = new Date().toISOString();
  match.currentTurnUserId = match.creatorId;
  match.scores = match.scores || {};
  match.scores[userId] = { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  initTimers(match);
  writeDB(db);

  io.to(`match:${match.id}`).emit('match:countdown', { matchId: match.id, seconds: 3 });
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/leave', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  if (![match.creatorId, match.joinerId].includes(userId)) return res.status(403).json({ error: 'Aap is match ke player nahi hain' });

  if (match.status === 'open') {
    const creator = db.users.find(u => u.id === match.creatorId);
    if (creator) {
      creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
      recalcBalance(creator);
    }
    match.status = 'cancelled_refunded';
    match.settledAt = new Date().toISOString();
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), balance: creator ? creator.balance : 0 });
  }

  if (match.status === 'active') {
    const result = forfeitMatch(db, match, userId, 'manual');
    if (!result) return res.status(400).json({ error: 'Match leave nahi ho paya' });
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), result });
  }

  res.status(400).json({ error: 'Match pehle hi khatam ho chuka hai' });
});

// ---------- ADMIN APIs ----------
app.post('/api/admin/login', (req, res) => {
  if (req.body.username === ADMIN_USER && req.body.password === ADMIN_PASS) {
    const token = crypto.randomBytes(24).toString('hex');
    adminSessions.set(token, Date.now() + ADMIN_TOKEN_TTL_MS);
    return res.json({ success: true, token });
  }
  res.status(401).json({ error: 'Galat admin credentials' });
});

app.get('/api/admin/data', requireAdmin, (req, res) => {
  const db = readDB();
  res.json({ ...db, users: db.users.map(safeUser) });
});

app.post('/api/admin/users/:id/wallet', requireAdmin, (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const delta = Number(req.body.delta || 0);
  if (!Number.isFinite(delta)) return res.status(400).json({ error: 'Invalid amount' });
  user.depositBalance = Math.max(0, (user.depositBalance || 0) + delta);
  recalcBalance(user);
  if (typeof req.body.blocked === 'boolean') user.blocked = req.body.blocked;
  writeDB(db);
  res.json({ success: true, balance: user.balance });
});

app.post('/api/admin/password-requests/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const item = db.passwordRequests.find(p => p.id === req.params.id);
  if (!item) return res.status(404).json({ error: 'Request nahi mili' });
  const user = db.users.find(u => u.phone === item.phone);
  if (user && req.body.newPassword) user.password = hashPassword(String(req.body.newPassword).trim());
  item.status = 'resolved';
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/deposits/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const dep = db.deposits.find(d => d.id === req.params.id);
  if (!dep || dep.status !== 'pending') return res.status(400).json({ error: 'Invalid deposit' });
  dep.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (dep.status === 'rejected') dep.rejectReason = String(req.body.reason || 'UTR mismatch').trim();
  if (dep.status === 'approved') {
    const user = db.users.find(u => u.id === dep.userId);
    if (user) {
      user.depositBalance = (user.depositBalance || 0) + dep.amount;
      recalcBalance(user);
      if (user.referredBy && user.referredBy !== user.referralCode) {
        const ref = db.users.find(u => u.referralCode === user.referredBy);
        if (ref && ref.id !== user.id) {
          const bonus = Math.floor((dep.amount * db.settings.referralPercent) / 100);
          ref.referralEarnings = (ref.referralEarnings || 0) + bonus;
          recalcBalance(ref);
          db.referralLogs.unshift({
            id: 'R' + Date.now(),
            type: 'deposit_bonus',
            referrerId: ref.id,
            referrerName: ref.name,
            fromUserId: user.id,
            fromUserName: user.name,
            amount: bonus,
            createdAt: new Date().toISOString()
          });
        }
      }
    }
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/withdrawals/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const wd = db.withdrawals.find(w => w.id === req.params.id);
  if (!wd || wd.status !== 'pending') return res.status(400).json({ error: 'Invalid withdrawal' });
  const user = db.users.find(u => u.id === wd.userId);
  wd.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (user) {
    user.lockedBalance = Math.max(0, (user.lockedBalance || 0) - wd.amount);
    if (wd.status === 'rejected') {
      wd.rejectReason = String(req.body.reason || 'Invalid UPI').trim();
      user.winningBalance = (user.winningBalance || 0) + wd.amount;
    }
    recalcBalance(user);
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/matches/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match || match.status !== 'active') return res.status(400).json({ error: 'Match active nahi hai' });
  const pool = match.entryFee * 2;
  const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const winner = db.users.find(u => u.id === req.body.winnerId);
  if (!winner) return res.status(404).json({ error: 'Winner nahi mila' });
  if (![match.creatorId, match.joinerId].includes(winner.id)) return res.status(400).json({ error: 'Winner is match ka player nahi hai' });
  winner.winningBalance = (winner.winningBalance || 0) + prize;
  recalcBalance(winner);
  creditReferralWinCommission(db, winner, prize, match.id);
  match.winnerId = winner.id;
  match.loserId = match.creatorId === winner.id ? match.joinerId : match.creatorId;
  match.winnerPrize = prize;
  match.status = 'completed';
  match.settledAt = new Date().toISOString();
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, prize });
});

app.post('/api/admin/settings', requireAdmin, (req, res) => {
  const db = readDB();
  const rawWin = Number(req.body.winnerPercent ?? db.settings.winnerPercent);
  const winPct = Number.isFinite(rawWin) ? Math.min(100, Math.max(50, rawWin)) : db.settings.winnerPercent;
  const upiId = typeof req.body.upiId === 'string' ? req.body.upiId.trim() : db.settings.upiId;
  const telegramUrl = typeof req.body.telegramUrl === 'string' ? req.body.telegramUrl.trim() : db.settings.telegramUrl;
  let savedQr = db.settings.qrImage;
  if (typeof req.body.qrImage === 'string' && req.body.qrImage.trim()) {
    savedQr = saveBase64Image(req.body.qrImage, 'admin-qr');
  }
  db.settings = {
    ...db.settings, upiId, telegramUrl, qrImage: savedQr,
    minDeposit: 20, maxDeposit: 100000, minWithdraw: 100, maxWithdraw: 5000,
    winnerPercent: winPct, commissionPercent: 100 - winPct, referralPercent: 2
  };
  writeDB(db);
  res.json({ success: true, settings: db.settings });
});

setInterval(() => {
  try {
  const db = readDB();
  let changed = false;
  const expired = expireOpenMatches(db);
  if (expired.length) { changed = true; expired.forEach(emitMatchUpdate); }
  for (const match of db.matches) {
    if (match.status !== 'active' || !match.startedAt) continue;
    const elapsed = Date.now() - new Date(match.startedAt).getTime();
    const limit = match.mode === '5_minute' ? FIVE_MIN_MS : STALE_MATCH_MS;
    if (elapsed >= limit) {
      if (settleMatchAutomatic(db, match)) { changed = true; emitMatchUpdate(match); }
      continue;
    }
    if (processTurnTimeouts(db, match)) { changed = true; emitMatchUpdate(match); }
  }
  if (changed) writeDB(db);
  } catch (err) {
    console.error('Background job error:', err);
  }
}, 1000);

// ---------- USER APP (LudoLona) ----------
app.get('/', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>LudoLona</title>
<style>
:root{--bg:#f4f6fb;--card:#ffffff;--ink:#0f172a;--muted:#64748b;--line:#e2e8f0;--green:#16a34a;--navy:#0f172a;--gold:#facc15}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,sans-serif;background:var(--bg);color:var(--ink);padding-bottom:84px}
.wrap{max-width:600px;margin:auto;padding:12px}
.topbar{position:sticky;top:0;z-index:30;display:flex;justify-content:space-between;align-items:center;background:#fff;border-bottom:1px solid var(--line);padding:10px 14px}
.brand{display:flex;align-items:center;gap:8px;font-weight:900}
.logo-badge{width:34px;height:34px;border-radius:10px;background:linear-gradient(135deg,#f59e0b,#ef4444);display:grid;place-items:center;color:#fff;font-size:16px}
.cash-pill{background:var(--navy);color:#fff;border:none;border-radius:999px;padding:7px 12px;font-weight:800;cursor:pointer;display:flex;align-items:center;gap:6px}
.cash-pill .plus{background:var(--gold);color:#0f172a;border-radius:50%;width:18px;height:18px;display:inline-grid;place-items:center;font-weight:900}
.login-btn{background:var(--navy);color:#fff;border:none;border-radius:999px;padding:8px 16px;font-weight:800;cursor:pointer}
.card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:16px;margin-bottom:12px}
.mode-card{display:flex;justify-content:space-between;align-items:center;border-radius:18px;padding:18px;margin-bottom:12px;color:#fff;cursor:pointer}
.mode-5min{background:linear-gradient(125deg,#1d4ed8,#0ea5e9)}
.mode-25turn{background:linear-gradient(125deg,#0f766e,#16a34a)}
.mode-classic{background:linear-gradient(125deg,#15803d,#22c55e)}
.tag-pill{display:inline-block;background:rgba(255,255,255,.22);padding:4px 9px;border-radius:999px;font-size:11px;font-weight:800;margin-right:6px}
.turn-tag{font-size:10px;padding:2px 7px;border-radius:999px;background:rgba(15,23,42,.35);color:#fff;font-weight:900;margin-left:6px}
.match-row{background:#fff;border:1px solid var(--line);border-radius:16px;padding:14px;margin-bottom:10px}
.match-top{display:flex;justify-content:space-between;font-size:12px;color:var(--muted);font-weight:700;margin-bottom:10px}
.match-grid{display:grid;grid-template-columns:1fr auto 1fr;gap:8px;align-items:center}
.pool-box{background:#f1f5f9;border-radius:12px;padding:10px;text-align:center;font-weight:900}
.ready-pill{background:#fef3c7;color:#b45309;padding:6px 12px;border-radius:999px;font-size:12px;font-weight:800}
.entry-btn{background:var(--green);color:#fff;border:none;border-radius:12px;padding:11px 16px;font-weight:900;cursor:pointer}
.wallet-card{background:#fff;border:1px solid var(--line);border-radius:18px;padding:18px;margin-bottom:12px}
.bal-big{font-size:32px;font-weight:900;margin:6px 0}
.chip-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin:12px 0}
.chip{background:#f1f5f9;color:var(--ink);border:1px solid var(--line);border-radius:12px;padding:10px;font-weight:800;cursor:pointer}
.chip.active{background:#dcfce7;border-color:var(--green);color:#14532d}
input,select,button.full{width:100%;padding:12px;margin:6px 0;border-radius:12px;font-size:14px}
input,select{background:#f8fafc;color:var(--ink);border:1px solid var(--line)}
.btn{background:var(--green);color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-navy{background:var(--navy);color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-blue{background:#4f46e5;color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-red{background:#ef4444;color:#fff;border:none;font-weight:800;cursor:pointer}
.hud-bar{display:flex;justify-content:space-between;align-items:center;background:#fff;border:1px solid var(--line);border-radius:16px;padding:12px 14px;margin-bottom:10px}
.hearts{display:flex;gap:6px;font-size:20px}
.heart.lost{filter:grayscale(1) brightness(.25);opacity:.55}
.ludo-board{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;background:#0f172a;padding:8px;border-radius:18px;margin:10px 0}
.quad{border-radius:12px;padding:10px;min-height:112px;display:flex;flex-direction:column;justify-content:space-between;color:#fff;font-weight:800}
.q-red{background:#ef4444}.q-green{background:#16a34a}.q-yellow{background:#eab308;color:#0f172a}.q-blue{background:#2563eb}
.q-center{background:#f8fafc;color:#0f172a;display:grid;place-items:center;border-radius:12px;font-size:22px}
.tokens{display:flex;gap:6px;flex-wrap:wrap}
.tok{width:22px;height:22px;border-radius:50%;background:#fff;color:#0f172a;display:grid;place-items:center;font-size:11px;font-weight:900}
.dice-ring{width:92px;height:92px;padding:6px;border-radius:24px;background:conic-gradient(var(--gold) var(--p,100%),#e2e8f0 0);display:grid;place-items:center;margin:10px auto}
.dice-btn{width:100%;height:100%;border-radius:18px;border:none;background:#0f172a;color:#fff;font-size:34px;cursor:pointer}
.nav{position:fixed;bottom:0;left:0;right:0;display:grid;grid-template-columns:repeat(5,1fr);background:#fff;border-top:1px solid var(--line);padding:6px 0;z-index:30}
.nav button{background:none;border:none;color:var(--muted);font-size:11px;font-weight:800;cursor:pointer;padding:6px 2px}
.nav button.active{color:var(--navy)}
.row{border-bottom:1px solid var(--line);padding:8px 0;font-size:13px}
.avatar{width:64px;height:64px;border-radius:50%;object-fit:cover;background:#e2e8f0}
.res-avatar{width:54px;height:54px;border-radius:50%;object-fit:cover;background:#e2e8f0}
.popup{position:fixed;inset:0;background:rgba(15,23,42,.7);display:none;align-items:center;justify-content:center;z-index:90;padding:16px}
.popup-card{background:#fff;color:var(--ink);border-radius:18px;padding:22px;max-width:380px;width:100%;text-align:center}
.res-grid{display:grid;grid-template-columns:1fr 1fr;gap:12px;margin:14px 0}
.res-player{background:#f8fafc;border:1px solid var(--line);border-radius:14px;padding:10px}
/* ===== Entry page (video style, light) ===== */
.back-pill{background:#fff;border:1px solid var(--line);border-radius:10px;padding:8px 12px;font-weight:800;cursor:pointer}
.live-pill{background:#fee2e2;color:#dc2626;padding:6px 12px;border-radius:999px;font-weight:900;font-size:12px}
.mode-chip{background:#e8eaff;color:#4338ca;border-radius:14px;padding:12px 14px;font-weight:800;font-size:14px;margin-bottom:12px}
.sec-label{display:flex;justify-content:space-between;align-items:center;font-size:12px;letter-spacing:.14em;font-weight:900;color:#475569;margin:4px 4px 10px}
.sec-label i{font-style:normal;color:#dc2626;letter-spacing:.06em}
.mrow{background:#fff;border:1px solid var(--line);border-radius:18px;padding:12px 14px;margin-bottom:10px;box-shadow:0 2px 10px rgba(15,23,42,.05)}
.mrow-top{display:flex;justify-content:space-between;align-items:center;font-size:11px;color:#64748b;font-weight:800;letter-spacing:.06em;margin-bottom:10px}
.mrow-top em{font-style:italic;color:#0f172a;margin:0 2px}
.mrow-top .clk{color:#a78bfa;font-size:15px}
.mrow-body{display:grid;grid-template-columns:1fr auto 1fr;gap:8px;align-items:center}
.mrow-body small{display:block;font-size:9px;letter-spacing:.16em;font-weight:900;color:#94a3b8;margin-bottom:4px}
.mrow-body .col-r{text-align:right}
.pool-pill{display:inline-block;background:#f1f5f9;border-radius:999px;padding:8px 16px;font-weight:900;font-size:16px}
.ready-pill2{background:#fef3c7;color:#b45309;padding:6px 12px;border-radius:999px;font-size:12px;font-weight:800;white-space:nowrap}
.entry-go{background:linear-gradient(#10c98f,#059669);color:#fff;border:none;border-radius:999px;padding:11px 22px;font-weight:900;font-size:16px;cursor:pointer;box-shadow:0 6px 14px rgba(5,150,105,.35)}
.priv-row{display:grid;grid-template-columns:1fr 1fr;gap:8px}
/* ===== Dark full-screen pages (lobby / found / game) ===== */
.dark-full{position:fixed;inset:0;z-index:60;overflow-y:auto;color:#fff;background:radial-gradient(120% 70% at 50% 0%,#24489f 0%,#0f2362 48%,#071231 100%)}
.dk-in{max-width:480px;margin:0 auto;padding:12px 12px 28px;min-height:100%}
.sq-btn{width:38px;height:38px;border-radius:11px;border:1px solid rgba(255,255,255,.2);background:linear-gradient(#2c4a92,#1a2d63);color:#fff;font-size:18px;font-weight:900;cursor:pointer;margin:0;padding:0}
.lob-top{display:flex;justify-content:space-between;align-items:flex-start}
.lob-center{text-align:center}
.gold-title{display:inline-block;background:linear-gradient(#ffd966,#e0a82e);color:#4a2f00;font-weight:900;letter-spacing:.2em;border-radius:14px;padding:10px 26px;font-size:15px;box-shadow:0 6px 18px rgba(0,0,0,.35)}
.dk-pill{display:inline-block;background:linear-gradient(#233b7c,#16285c);border:1px solid rgba(245,196,81,.55);color:#fff;font-size:10px;letter-spacing:.22em;font-weight:900;border-radius:999px;padding:7px 22px;margin-top:8px}
.lob-card{margin-top:26px;border:1px solid rgba(245,196,81,.5);background:linear-gradient(#1b3070,#10224f);border-radius:20px;padding:14px 10px 16px;box-shadow:0 10px 30px rgba(0,0,0,.4)}
.lob-head{text-align:center;font-size:10px;letter-spacing:.24em;font-weight:900;color:#f5c451;margin-bottom:14px}
.lob-vs{display:grid;grid-template-columns:1fr auto 1fr;align-items:center;gap:6px;text-align:center}
.lob-pl{display:flex;flex-direction:column;align-items:center;gap:6px}
.av-ring{width:74px;height:74px;border-radius:50%;padding:3px;background:linear-gradient(#ffd966,#c88a14);box-shadow:0 0 0 3px rgba(245,196,81,.25)}
.av-ring.dim{filter:grayscale(.7) brightness(.8)}
.av-ring img{width:100%;height:100%;border-radius:50%;object-fit:cover;display:block;background:#cbd5e1}
.pl-name{font-size:11px;font-weight:900;background:rgba(7,18,49,.7);border-radius:8px;padding:3px 8px;max-width:110px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.st{font-size:8px;letter-spacing:.14em;font-weight:900;border-radius:999px;padding:3px 10px}
.st.ready{background:#f5c451;color:#4a2f00}.st.wait{background:#334a8a;color:#cbd5e1}
.col-tag{font-size:8px;letter-spacing:.14em;font-weight:900;border-radius:999px;padding:3px 10px;border:1px solid}
.col-tag.blue{color:#93c5fd;border-color:#3b82f6}.col-tag.green{color:#86efac;border-color:#22c55e}
.vs-badge{font-size:30px;font-weight:900;font-style:italic;background:linear-gradient(#ffe27a,#d98f10);-webkit-background-clip:text;background-clip:text;color:transparent;filter:drop-shadow(0 3px 0 #7a4a00);padding:0 4px}
.fee-bar{margin-top:16px;display:grid;grid-template-columns:1fr 1fr;border:1px solid rgba(245,196,81,.45);background:linear-gradient(#1b3070,#10224f);border-radius:16px;padding:10px 0;text-align:center}
.fee-bar small{display:block;font-size:8px;letter-spacing:.2em;color:#9fb3e6;font-weight:900;margin-bottom:4px}
.fee-bar b{font-size:20px;color:#fff}.fee-bar>div+div{border-left:1px solid rgba(245,196,81,.35)}
.wait-text{text-align:center;font-size:11px;font-weight:800;margin:46px 0 14px;color:#dbe6ff}
.cancel-btn{display:block;margin:0 auto;background:#ef4444;color:#fff;border:none;border-radius:12px;padding:11px 26px;font-weight:900;cursor:pointer}
.found-wrap{text-align:center;padding-top:34px}
.found-vs{display:grid;grid-template-columns:1fr auto 1fr;align-items:center;margin:46px 0 30px}
.found-vs .av-ring{width:92px;height:92px;margin:0 auto}
.cd-num{font-size:56px;font-weight:900;color:#f5c451;text-shadow:0 4px 0 #7a4a00}
.fee-pill{display:inline-block;margin-top:14px;background:linear-gradient(#233b7c,#16285c);border:1px solid rgba(245,196,81,.55);border-radius:16px;padding:10px 38px}
.fee-pill small{display:block;font-size:8px;letter-spacing:.22em;color:#9fb3e6;font-weight:900}.fee-pill b{font-size:22px}
/* ===== Game ===== */
.g-top{display:flex;align-items:center;gap:8px}
.pool-pill2{display:flex;align-items:center;gap:8px;background:linear-gradient(#233b7c,#16285c);border:1px solid rgba(245,196,81,.6);border-radius:999px;padding:4px 16px 4px 8px;margin-left:4px}
.pool-pill2 .tr{font-size:20px}.pool-pill2 small{display:block;font-size:7px;letter-spacing:.2em;color:#f5c451;font-weight:900}.pool-pill2 b{font-size:15px}
.timer-pill{display:inline-flex;align-items:center;gap:6px;margin-top:10px;background:rgba(7,18,49,.75);border:1px solid rgba(34,197,94,.7);color:#4ade80;border-radius:999px;padding:5px 14px;font-weight:900;font-size:15px}
.g-opp{display:grid;grid-template-columns:1fr auto auto;align-items:center;gap:8px;margin-top:2px}
.g-opp .turn-wrap{text-align:right}
.turn-pill{display:inline-flex;align-items:center;gap:6px;background:rgba(7,18,49,.8);border:1px solid rgba(147,197,253,.4);border-radius:999px;padding:5px 12px;font-size:9px;letter-spacing:.12em;font-weight:900}
.turn-pill.mine{border-color:#f5c451;color:#fde68a}
.turn-pill:before{content:"";width:7px;height:7px;border-radius:50%;background:#60a5fa}.turn-pill.mine:before{background:#f5c451}
.dice-box{width:44px;height:44px;border-radius:12px;background:#fff;color:#0f172a;display:grid;place-items:center;font-size:34px;line-height:1;border:3px solid #60a5fa;box-shadow:0 4px 10px rgba(0,0,0,.35);user-select:none}
.dice-box.mine.ready{border-color:#facc15;cursor:pointer;animation:pulse .6s infinite alternate}
.dice-box.rolling{animation:shake .35s}
.av-wrap{position:relative;width:52px;height:52px;border-radius:50%;padding:3px;background:conic-gradient(#facc15 var(--p,0%),rgba(255,255,255,.18) 0)}
.av-wrap img{width:100%;height:100%;border-radius:50%;object-fit:cover;display:block;background:#cbd5e1}
.av-wrap .secs{position:absolute;right:-6px;top:-6px;background:#16a34a;color:#fff;border-radius:999px;font-size:8px;font-weight:900;padding:2px 5px;display:none}
.av-wrap.active .secs{display:block}
.p-meta{font-size:11px;font-weight:900;text-align:center}
.p-hearts{font-size:9px;letter-spacing:1px;text-align:center}.heart2.lost{filter:grayscale(1) brightness(.3)}
.board-wrap{margin:10px 0}
.board{position:relative;width:100%;aspect-ratio:1;display:grid;grid-template-columns:repeat(15,1fr);grid-template-rows:repeat(15,1fr);background:#0b1b45;border:3px solid #f5c451;border-radius:16px;overflow:hidden;box-shadow:0 14px 34px rgba(0,0,0,.5)}
.cell{position:relative;background:#fbf3dd;border:.5px solid #d9c9a0;display:grid;place-items:center;min-width:0;min-height:0}
.cell.c-red{background:#ef4444}.cell.c-green{background:#22c55e}.cell.c-yellow{background:#facc15}.cell.c-blue{background:#2563eb}
.cell.star:after{content:"\\2605";color:#d99a14;font-size:clamp(8px,2.6vw,13px);position:absolute}
.cell.c-red.star:after,.cell.c-green.star:after,.cell.c-yellow.star:after,.cell.c-blue.star:after{color:#fff}
.cell.flash{animation:flash .8s}
.tks{position:relative;z-index:3;width:100%;height:100%;display:flex;align-items:center;justify-content:center;gap:0}
.base{margin:3%;border-radius:16px;display:grid;place-items:center;box-shadow:inset 0 -6px 0 rgba(0,0,0,.18),0 4px 8px rgba(0,0,0,.3);position:relative}
.b-red{background:linear-gradient(#f05a5a,#dc2626);grid-area:1/1/7/7}.b-green{background:linear-gradient(#34d27a,#16a34a);grid-area:1/10/7/16}
.b-blue{background:linear-gradient(#3b82f6,#1d4ed8);grid-area:10/1/16/7}.b-yellow{background:linear-gradient(#fcd34d,#eab308);grid-area:10/10/16/16}
.base .crown{font-size:clamp(22px,9vw,40px);opacity:.28}
.score-c{position:absolute;inset:0;margin:auto;width:56%;height:56%;border-radius:50%;background:#fff;color:#0f172a;display:flex;flex-direction:column;align-items:center;justify-content:center;font-weight:900;box-shadow:0 4px 8px rgba(0,0,0,.35)}
.score-c small{font-size:clamp(7px,2.4vw,10px);color:#64748b}.score-c b{font-size:clamp(16px,6vw,28px);line-height:1}
.mover{position:absolute;bottom:7%;left:0;right:0;text-align:center;font-size:clamp(5px,1.9vw,8px);letter-spacing:.1em;font-weight:900;color:#fff}
.mover span{background:rgba(0,0,0,.5);border-radius:999px;padding:2px 8px}
.centre{grid-area:7/7/10/10;position:relative;background:conic-gradient(from -45deg,#22c55e 0 90deg,#facc15 90deg 180deg,#2563eb 180deg 270deg,#ef4444 270deg 360deg);display:grid;place-items:center}
.centre .home-ic{width:46%;height:46%;border-radius:50%;background:radial-gradient(#ffe27a,#e0a82e);display:grid;place-items:center;font-size:clamp(12px,4.6vw,22px);box-shadow:0 3px 6px rgba(0,0,0,.4)}
.home-toks{position:absolute;inset:auto 0 3% 0;display:flex;justify-content:center;gap:2px}
.home-toks i{width:clamp(6px,2vw,10px);height:clamp(6px,2vw,10px);border-radius:50%;border:1px solid #fff}
.home-toks i.me{background:#1d4ed8}.home-toks i.opp{background:#16a34a}
.pawn{position:relative;width:74%;height:74%;border-radius:50% 50% 42% 42%;border:1.5px solid #fff;display:grid;place-items:center;box-shadow:0 2px 4px rgba(0,0,0,.45);margin:0 -6%}
.pawn.me{background:radial-gradient(circle at 35% 28%,#93c5fd,#1d4ed8 62%,#10307f)}
.pawn.opp{background:radial-gradient(circle at 35% 28%,#86efac,#16a34a 62%,#0a5527)}
.pawn b{font-size:clamp(7px,2.4vw,11px);color:#fff;text-shadow:0 1px 2px #000;line-height:1}
.pawn.block{box-shadow:0 0 0 2px #facc15,0 2px 4px rgba(0,0,0,.45)}
.pawn.movable{cursor:pointer;animation:pulse .6s infinite alternate;box-shadow:0 0 0 3px #facc15,0 0 12px #facc15;z-index:5}
.pawn.just{animation:pop .5s}
.g-me{display:grid;grid-template-columns:auto auto 1fr;align-items:center;gap:8px}
.g-me .p-meta{text-align:left}
.g-toast{position:fixed;left:50%;top:84px;transform:translateX(-50%);background:rgba(7,18,49,.92);border:1px solid #f5c451;color:#fde68a;border-radius:999px;padding:8px 18px;font-size:12px;font-weight:900;z-index:80;display:none;white-space:nowrap}
.ping{position:fixed;left:14px;bottom:14px;background:rgba(7,18,49,.75);border-radius:999px;padding:4px 10px;font-size:9px;font-weight:900;color:#4ade80}
.rule-note{margin:10px 2px 0;font-size:10px;color:#9fb3e6;text-align:center;line-height:1.5}
@keyframes pulse{from{transform:scale(1)}to{transform:scale(1.14)}}
@keyframes pop{0%{transform:scale(1.5)}100%{transform:scale(1)}}
@keyframes flash{0%,100%{box-shadow:none}50%{box-shadow:inset 0 0 0 40px rgba(239,68,68,.85)}}
@keyframes shake{0%{transform:rotate(0)}25%{transform:rotate(-18deg)}50%{transform:rotate(16deg)}75%{transform:rotate(-8deg)}100%{transform:rotate(0)}}
/* overrides / extras */
.dice-box{display:grid;grid-template:repeat(3,1fr)/repeat(3,1fr);padding:6px;font-size:0}
.pip{width:78%;height:78%;border-radius:50%;place-self:center}.pip.on{background:#111827}
.dark-on .topbar,.dark-on .nav,.dark-on #backToMatch{display:none}
.hrt{color:#ef4444;font-size:11px;margin:0 1px}.hrt.lost{color:#475569}
.crown{color:rgba(255,255,255,.55)}
.house-svg{width:60%;height:60%}
.tks{flex-wrap:wrap;align-content:center}
.tks .pawn:not(:only-child){margin:0}
.pawn{border:none;background:transparent;box-shadow:none;padding:0;overflow:visible}
.pawn.me,.pawn.opp{background:transparent}
.pawn svg{width:100%;height:100%;display:block;filter:drop-shadow(0 3px 3px rgba(0,0,0,.45))}
.pawn b{position:absolute;top:24%;left:50%;transform:translateX(-50%);font-size:clamp(6px,2vw,10px);color:#fff;text-shadow:0 1px 2px rgba(0,0,0,.75);pointer-events:none}
.pawn.block:after{content:"×2";position:absolute;top:-5px;right:-6px;background:#facc15;color:#0f172a;font-size:8px;font-weight:900;padding:1px 3px;border-radius:999px;line-height:1}
.pawn.movable{animation:hopBounce .55s infinite alternate;filter:drop-shadow(0 0 6px #facc15)}
.pawn.just{animation:hopStep .38s ease}
.snd-btn{background:#f1f5f9;border:1px solid var(--line);border-radius:999px;padding:6px 10px;font-size:12px;font-weight:800;cursor:pointer;margin-left:6px}
@keyframes hopBounce{from{transform:translateY(0) scale(1)}to{transform:translateY(-4px) scale(1.12)}}
@keyframes hopStep{0%{transform:translateY(0) scale(1)}50%{transform:translateY(-10px) scale(1.18)}100%{transform:translateY(0) scale(1)}}
</style></head><body>

<div class="topbar">
  <div class="brand">
    <button onclick="openTab('profile')" style="background:none;border:none;font-size:20px;cursor:pointer">☰</button>
    <div class="logo-badge">🎲</div>
    <span>LudoLona</span>
  </div>
  <div>
    <button id="topWalletBtn" class="cash-pill" style="display:none" onclick="openTab('wallet')">
      <span>CASH ₹<span id="topBal">0</span></span><span class="plus">+</span>
    </button>
    <button id="topLoginBtn" class="login-btn" onclick="openTab('auth')">LOGIN</button>
    <button id="muteBtn" class="snd-btn" onclick="toggleMute()">🔊</button>
  </div>
</div>

<div class="wrap">
  <button id="backToMatch" class="btn-blue full" style="display:none" onclick="returnToMatch()">▶ Match mein wapas jao</button>

  <section id="tab-auth" style="display:none">
    <div class="card"><h3>Login</h3><input id="lPhone" placeholder="Mobile Number"><input id="lPass" type="password" placeholder="Password"><button class="btn full" onclick="login()">Login</button>
      <button class="btn-navy full" onclick="forgotPwd()">Forgot Password?</button></div>
    <div class="card"><h3>Register</h3><input id="rName" placeholder="Full Name"><input id="rPhone" placeholder="Mobile Number"><input id="rPass" type="password" placeholder="Password"><input id="rRef" placeholder="Referral Code (Optional)"><button class="btn full" onclick="register()">Create Account</button></div>
  </section>

  <section id="tab-home">
    <div class="card">
      <h3 style="margin:0 0 8px">Join Private Room (Code Only)</h3>
      <div style="display:flex;gap:8px">
        <input id="joinCodeInput" placeholder="Enter Room Code" style="margin:0">
        <button class="btn-navy" style="border:none;border-radius:12px;padding:0 16px;font-weight:800;cursor:pointer" onclick="joinByCode()">Join</button>
      </div>
    </div>
    <div class="mode-card mode-5min" onclick="selectMode('5_minute')">
      <div><h3 style="margin:8px 0 4px">5 Minute Mode</h3></div>
      <div style="font-size:36px">⏱️</div>
    </div>
    <div class="mode-card mode-25turn" onclick="selectMode('25_turn')">
      <div><h3 style="margin:8px 0 4px">25 Turn Mode</h3></div>
      <div style="font-size:36px">🔢</div>
    </div>
    <div class="mode-card mode-classic" onclick="selectMode('classic_4goti')">
      <div><h3 style="margin:8px 0 4px">Classic Ludo</h3></div>
      <div style="font-size:36px">🎯</div>
    </div>
  </section>

  <section id="tab-matches" style="display:none">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:10px">
      <button class="back-pill" onclick="openTab('home')">← Modes</button>
      <span class="live-pill">● LIVE NOW</span>
    </div>
    <div class="mode-chip" id="modeTitle"></div>
    <div class="sec-label"><span>AVAILABLE MATCHES</span><i>● LIVE NOW</i></div>
    <div id="modeMatches"></div>
    <div class="card" style="margin-top:6px">
      <b>Private Room</b> <small style="color:var(--muted)">(sirf code se join hoga)</small>
      <div class="priv-row"><select id="roomTier"></select><input id="roomCode" placeholder="Room code"></div>
      <button class="btn full" onclick="createMatch()">Create Private Room</button>
    </div>
  </section>

  <section id="tab-matching" class="dark-full" style="display:none">
    <div class="dk-in">
      <div class="lob-top">
        <button class="sq-btn" onclick="leaveMatch()">←</button>
        <div class="lob-center"><div class="dk-pill" style="margin-top:0">MATCH LOBBY</div><br><div class="dk-pill" id="lobMode">SCORE</div></div>
        <button class="sq-btn" onclick="refreshGame()">⟳</button>
      </div>
      <div class="lob-card">
        <div class="lob-head">GET READY TO ROLL</div>
        <div class="lob-vs">
          <div class="lob-pl"><div class="av-ring"><img id="lobImg1" alt=""></div><div class="pl-name" id="lobName1"></div><span class="st ready">READY</span><span class="col-tag blue">BLUE</span></div>
          <div class="vs-badge">VS</div>
          <div class="lob-pl"><div class="av-ring dim"><img id="lobImg2" alt=""></div><div class="pl-name" id="lobName2">Searching...</div><span class="st wait">WAITING</span><span class="col-tag green">GREEN</span></div>
        </div>
      </div>
      <div class="fee-bar"><div><small>ENTRY FEE</small><b>₹<span id="lobFee">0</span></b></div><div><small>PRIZE POOL</small><b>₹<span id="matchPoolText">0</span></b></div></div>
      <div class="wait-text" id="waitCodeText">Waiting for opponent...</div>
      <button class="cancel-btn" onclick="leaveMatch()">Cancel Match</button>
    </div>
  </section>

  <section id="tab-countdown" class="dark-full" style="display:none">
    <div class="dk-in found-wrap">
      <div class="gold-title">MATCH FOUND</div><br>
      <div class="dk-pill" id="fndMode">SCORE</div>
      <div class="found-vs">
        <div class="lob-pl"><div class="av-ring"><img id="fndImg1" alt=""></div><div class="pl-name" id="fndName1"></div></div>
        <div class="vs-badge" style="font-size:42px">VS</div>
        <div class="lob-pl"><div class="av-ring"><img id="fndImg2" alt=""></div><div class="pl-name" id="fndName2"></div></div>
      </div>
      <div class="cd-num" id="cdNum">3</div>
      <div class="fee-pill"><small>PRIZE POOL</small><b>₹<span id="fndPool">0</span></b></div>
    </div>
  </section>

  <section id="tab-game" class="dark-full" style="display:none">
    <div class="dk-in">
      <div class="g-top">
        <button class="sq-btn" onclick="leaveActive()">←</button>
        <button class="sq-btn" onclick="refreshGame()">⟳</button>
        <div class="pool-pill2"><span class="tr">🏆</span><div><small>PRIZE POOL</small><b>₹<span id="gPool">0</span></b></div></div>
      </div>
      <div><span class="timer-pill" id="hudModeStat">05:00</span></div>
      <div class="g-opp">
        <div class="turn-wrap"><span class="turn-pill" id="oppStatus">OPPONENT'S TURN</span></div>
        <div class="dice-box" id="oppDice">⚀</div>
        <div>
          <div class="av-wrap" id="oppAv"><img id="oppImg" alt=""><span class="secs" id="oppSecs">15s</span></div>
          <div class="p-meta" id="oppName">Opponent</div><div class="p-hearts" id="oppHearts"></div>
        </div>
      </div>
      <div class="board-wrap"><div class="board" id="board"></div></div>
      <div class="g-me">
        <div>
          <div class="av-wrap" id="meAv"><img id="meImg" alt=""><span class="secs" id="meSecs">15s</span></div>
          <div class="p-meta" id="meName">You</div><div class="p-hearts" id="meHearts"></div>
        </div>
        <div class="dice-box mine" id="meDice" onclick="rollDice()">⚀</div>
        <div><span class="turn-pill" id="meStatus">YOUR TURN</span></div>
      </div>
    </div>
    <div class="g-toast" id="gToast"></div>
    <div class="ping" id="pingTxt">● -- ms</div>
  </section>

  <section id="tab-wallet" style="display:none">
    <div class="wallet-card"><small style="color:var(--muted);font-weight:800">DEPOSIT CASH</small><div class="bal-big">₹<span id="wDep">0</span></div><button class="btn-blue full" onclick="openAddMoney()">+ ADD MONEY</button></div>
    <div class="wallet-card"><small style="color:var(--muted);font-weight:800">WINNING CASH</small><div class="bal-big">₹<span id="wWin">0</span></div>
      <small style="color:var(--muted)">Locked (Pending Withdraw): <b>₹<span id="wLock">0</span></b></small>
      <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:8px"><button class="btn" onclick="openTab('withdraw')">↑ WITHDRAW</button><button onclick="convertWinning()" style="background:#fff;border:1px solid var(--line);border-radius:12px;font-weight:800;cursor:pointer">⇄ CONVERT</button></div></div>
    <div class="wallet-card"><small style="color:var(--muted);font-weight:800">REFERRAL EARNING (2%)</small><div class="bal-big">₹<span id="wRef">0</span></div><button class="btn-navy full" style="background:#f59e0b;color:#0f172a" onclick="redeemRef()">REDEEM</button></div>
    <div class="card">
      <h3>History</h3>
      <h4 style="margin:8px 0 4px;color:var(--muted)">Games History</h4><div id="gameHist"></div>
      <h4 style="margin:12px 0 4px;color:var(--muted)">Deposits</h4><div id="depHist"></div>
      <h4 style="margin:12px 0 4px;color:var(--muted)">Withdrawals</h4><div id="wdHist"></div>
      <h4 style="margin:12px 0 4px;color:var(--muted)">Referrals</h4><div id="refHist"></div>
    </div>
  </section>

  <section id="tab-addmoney" style="display:none">
    <div class="card">
      <h3>Add Cash</h3>
      <input id="depAmt" type="number" value="20" min="20" max="100000">
      <div class="chip-grid"><button class="chip" onclick="setDepAmt(100)">+100</button><button class="chip" onclick="setDepAmt(500)">+500</button><button class="chip" onclick="setDepAmt(1000)">+1000</button><button class="chip" onclick="setDepAmt(5000)">+5000</button></div>
      <button class="btn-navy full" onclick="showQrStep()">SHOW QR</button>
    </div>
    <div id="qrBox" class="card" style="display:none;text-align:center">
      <div>ORDER: <b id="qrOrderId"></b> · PAY: ₹<b id="qrPayAmt"></b></div>
      <p>UPI ID: <b id="upiIdText"></b></p>
      <img id="qrImg" style="max-width:210px;display:none;margin:8px auto;border-radius:12px">
      <input id="depUtr" placeholder="Enter UTR / Ref No">
      <button class="btn full" onclick="submitDeposit()">Submit Payment Proof</button>
    </div>
  </section>

  <section id="tab-withdraw" style="display:none">
    <div class="card"><h3>Withdraw Winning Cash</h3><p>Available: <b>₹<span id="wdAvail">0</span></b></p><input id="wdAmt" type="number" placeholder="100 - 5000"><input id="wdUpi" placeholder="name@upi"><button class="btn full" onclick="submitWithdraw()">Request Withdraw</button></div>
  </section>

  <section id="tab-profile" style="display:none">
    <div class="card" style="text-align:center">
      <img id="pAvatar" class="avatar" src=""><br>
      <input type="file" accept="image/*" onchange="onAvatarFile(event)">
      <input id="pName" placeholder="Username">
      <button class="btn full" onclick="saveProfile()">Save Profile</button>
      <p>Referral Code: <b id="refCodeText"></b> (<span id="refCount">0</span> invited)</p>
      <a id="helpCenterLink" href="#" target="_blank" rel="noopener" style="display:block;text-decoration:none;margin:8px 0"><button type="button" class="btn-blue full" style="margin:0">Help Center (Telegram)</button></a>
      <button class="btn-red full" onclick="logout()">Logout</button>
    </div>
  </section>
</div>

<div id="resultPopup" class="popup">
  <div class="popup-card">
    <h2 id="resTitle" style="margin:0 0 6px">Match Result</h2>
    <p id="resSub" style="color:var(--muted);margin:0"></p>
    <div class="res-grid">
      <div class="res-player">
        <img id="resP1Img" class="res-avatar" src="">
        <div id="resP1Name" style="font-weight:900;margin-top:6px"></div>
        <div id="resP1Score" style="color:var(--green);font-weight:900"></div>
      </div>
      <div class="res-player">
        <img id="resP2Img" class="res-avatar" src="">
        <div id="resP2Name" style="font-weight:900;margin-top:6px"></div>
        <div id="resP2Score" style="color:var(--green);font-weight:900"></div>
      </div>
    </div>
    <button class="btn full" onclick="closeResultPopup()">OK</button>
  </div>
</div>

<nav class="nav">
  <button id="nav-home" class="active" onclick="openTab('home')">HOME</button>
  <button id="nav-matches" onclick="openTab('matches')">LIVE</button>
  <button id="nav-game" onclick="openTab('game')">BOARD</button>
  <button id="nav-wallet" onclick="openTab('wallet')">WALLET</button>
  <button id="nav-profile" onclick="openTab('profile')">ACCOUNT</button>
</nav>

<script src="/socket.io/socket.io.js"></script>
<script>
const socket = io();
let muted = localStorage.getItem('ll_muted') === '1';
let audioCtx = null;
function playTone(freq, dur=0.08, type='sine', vol=0.12, delay=0){
  if(muted) return;
  try{
    audioCtx = audioCtx || new (window.AudioContext || window.webkitAudioContext)();
    if(audioCtx.state === 'suspended') audioCtx.resume();
    const t0 = audioCtx.currentTime + delay;
    const osc = audioCtx.createOscillator();
    const gain = audioCtx.createGain();
    osc.type = type;
    osc.frequency.setValueAtTime(freq, t0);
    gain.gain.setValueAtTime(vol, t0);
    gain.gain.exponentialRampToValueAtTime(0.001, t0 + dur);
    osc.connect(gain); gain.connect(audioCtx.destination);
    osc.start(t0); osc.stop(t0 + dur);
  }catch(e){}
}
const SFX = {
  click: ()=>playTone(620,0.04,'triangle',0.07),
  dice: ()=>{ [300,420,360,520].forEach((f,i)=>playTone(f,0.045,'square',0.05,i*0.05)); },
  step: (n=1)=>{ for(let i=0;i<Math.min(6,n);i++) playTone(460+i*55,0.06,'sine',0.1,i*0.09); },
  cut: ()=>{ playTone(210,0.14,'sawtooth',0.14,0); playTone(120,0.18,'sawtooth',0.14,0.08); },
  home: ()=>{ [523,659,784,1046].forEach((f,i)=>playTone(f,0.12,'triangle',0.12,i*0.08)); },
  win: ()=>{ [523,659,784,1046,1318].forEach((f,i)=>playTone(f,0.16,'triangle',0.14,i*0.1)); },
  lose: ()=>{ [360,290,220].forEach((f,i)=>playTone(f,0.16,'sawtooth',0.09,i*0.12)); }
};
function toggleMute(){ muted=!muted; localStorage.setItem('ll_muted',muted?'1':'0'); const b=document.getElementById('muteBtn'); if(b) b.textContent=muted?'🔇':'🔊'; SFX.click(); }
function pawn3DSvg(isMe){
  const c1 = isMe ? '#60a5fa' : '#4ade80';
  const c2 = isMe ? '#1d4ed8' : '#15803d';
  return '<svg viewBox="0 0 36 44"><ellipse cx="18" cy="40" rx="11" ry="3.5" fill="rgba(0,0,0,.35)"/><circle cx="18" cy="13" r="8.5" fill="url(#g)"/><path d="M9 37c1.5-10 5-15 9-15s7.5 5 9 15z" fill="'+c2+'"/><ellipse cx="18" cy="37" rx="11" ry="3.5" fill="'+c1+'"/><defs><radialGradient id="g" cx="35%" cy="30%"><stop offset="0%" stop-color="#fff"/><stop offset="35%" stop-color="'+c1+'"/><stop offset="100%" stop-color="'+c2+'"/></radialGradient></defs></svg>';
}
document.addEventListener('click', e=>{ if(e.target && e.target.closest('button')) SFX.click(); });
const TIERS = [10,20,50,100,200,300,500,1000,1500,2000,2500,3000,5000];
const MODE_NAMES = { '5_minute':'5 Minute Mode', '25_turn':'25 Turn Mode', classic_4goti:'Classic Ludo' };
let user = JSON.parse(localStorage.getItem('ll_user')||'null');
let settings = {}, currentMode = '5_minute', selectedTier = 10;
let activeMatchId = localStorage.getItem('ll_match') || null;
let currentMatch = null, countdownDoneForMatch = null;
let timeOffset = 0, myDeadline = 0, turnTick = null, currentOrderId = '', avatarData = '';
const esc = s => String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const api = (u,o={}) => fetch(u,{headers:{'Content-Type':'application/json'},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});

function openTab(t){
  if (t === 'game' && (!currentMatch || currentMatch.status !== 'active')) {
    return alert('Koi active match nahi hai.');
  }
  ['auth','home','matches','matching','countdown','game','wallet','addmoney','withdraw','profile'].forEach(k=>{
    const el=document.getElementById('tab-'+k); if(el) el.style.display = k===t ? 'block' : 'none';
  });
  ['home','matches','game','wallet','profile'].forEach(k=>{
    const b=document.getElementById('nav-'+k); if(b) b.classList.toggle('active', k===t);
  });
  document.body.classList.toggle('dark-on',['matching','countdown','game'].indexOf(t)>=0);
  if(t==='wallet' || t==='withdraw' || t==='profile') refreshUser();
  if(t==='matches') loadModeMatches();
}
function returnToMatch(){ if(currentMatch && currentMatch.status==='active') openTab('game'); }
async function forgotPwd(){
  const phone = prompt('Apna mobile number dalein:'); if(!phone) return;
  try{ await api('/api/forgot-password',{method:'POST',body:JSON.stringify({phone})}); alert('Reset request admin ko bhej di gayi.'); }catch(e){ alert(e.message); }
}
async function login(){
  try{ user=(await api('/api/login',{method:'POST',body:JSON.stringify({phone:lPhone.value,password:lPass.value})})).user; localStorage.setItem('ll_user',JSON.stringify(user)); const mb=document.getElementById('muteBtn'); if(mb) mb.textContent=muted?'🔇':'🔊';
boot(); }catch(e){ alert(e.message); }
}
async function register(){
  try{ user=(await api('/api/register',{method:'POST',body:JSON.stringify({name:rName.value,phone:rPhone.value,password:rPass.value,referralCode:rRef.value})})).user; localStorage.setItem('ll_user',JSON.stringify(user)); boot(); }catch(e){ alert(e.message); }
}
function logout(){ user=null; activeMatchId=null; currentMatch=null; localStorage.removeItem('ll_user'); localStorage.removeItem('ll_match'); boot(); }

// ===== VIDEO-STYLE ENTRY / LOBBY / BOARD =====
const AVATAR_FB='data:image/svg+xml;utf8,<svg xmlns="http://www.w3.org/2000/svg" width="80" height="80"><rect width="80" height="80" fill="%2394a3b8"/><circle cx="40" cy="30" r="14" fill="%23e2e8f0"/><path d="M12 80c2-22 18-30 28-30s26 8 28 30z" fill="%23e2e8f0"/></svg>';
const SHORT_MODE={'5_minute':'5 MINUTE','25_turn':'25 TURN',classic_4goti:'CLASSIC'};
const START={A:39,B:13};
const STAR_G=[0,8,13,21,26,34,39,47];
const TRACK=[];
for(let c=1;c<=5;c++)TRACK.push([6,c]);
for(let r=5;r>=0;r--)TRACK.push([r,6]);
TRACK.push([0,7],[0,8]);
for(let r=1;r<=5;r++)TRACK.push([r,8]);
for(let c=9;c<=14;c++)TRACK.push([6,c]);
TRACK.push([7,14],[8,14]);
for(let c=13;c>=9;c--)TRACK.push([8,c]);
for(let r=9;r<=14;r++)TRACK.push([r,8]);
TRACK.push([14,7],[14,6]);
for(let r=13;r>=9;r--)TRACK.push([r,6]);
for(let c=5;c>=0;c--)TRACK.push([8,c]);
TRACK.push([7,0],[6,0]);
const STAR_CELLS={}; STAR_G.forEach(g=>{STAR_CELLS[TRACK[g].join(',')]=1;});
const PIPS={1:[4],2:[0,8],3:[0,4,8],4:[0,2,6,8],5:[0,2,4,6,8],6:[0,2,3,5,6,8]};
const HOUSE='<svg class="house-svg" viewBox="0 0 24 24"><path fill="#fff" d="M12 3 2 12h3v8h5v-5h4v5h5v-8h3z"/></svg>';
const TROPHY='<svg width="22" height="22" viewBox="0 0 24 24"><path fill="#f5c451" d="M6 3h12v4a6 6 0 0 1-12 0zM4 4h2v3a3 3 0 0 1-2-3zm16 0h-2v3a3 3 0 0 0 2-3zM11 13h2v4h3v2H8v-2h3z"/></svg>';
let openList=[], rgMatchId=null, diceVal={}, lastRollAt=0, lastMoveAt=0, toastT=null, pingT=null;

function diceFace(v){ let h=''; const on=PIPS[v]||PIPS[1]; for(let i=0;i<9;i++) h+='<i class="pip'+(on.indexOf(i)>=0?' on':'')+'"></i>'; return h; }
function prizeOf(m){ return m.winnerPrize || Math.floor((m.entryFee||0)*2*((settings&&settings.winnerPercent)||95)/100); }
function gToastShow(t){ const el=document.getElementById('gToast'); if(!el) return; el.textContent=t; el.style.display='block'; clearTimeout(toastT); toastT=setTimeout(()=>{el.style.display='none';},1900); }
function measurePing(){ const t=performance.now(); fetch('/api/settings').then(()=>{ const ms=Math.round(performance.now()-t); pingTxt.textContent='● '+ms+' ms'; pingTxt.style.color= ms>200?'#f87171':'#4ade80'; }).catch(()=>{}); }

// ---------- entry page ----------
function selectMode(m){
  if(!user) return openTab('auth');
  currentMode=m; modeTitle.textContent=MODE_NAMES[m]||m;
  roomTier.innerHTML=TIERS.map(t=>'<option value="'+t+'">₹'+t+'</option>').join('');
  openTab('matches');
}
let tierStats={};
async function loadModeMatches(){
  if(!user) return;
  try{ openList = await api('/api/matches?mode='+currentMode); }catch(e){ openList=[]; }
  try{ tierStats = await api('/api/matches/stats?mode='+currentMode); }catch(e){ tierStats={}; }
  const pct = (settings&&settings.winnerPercent)||95;
  modeMatches.innerHTML = TIERS.map(t=>{
    const st = tierStats[t] || { playing: 0, waiting: 0 };
    const waiting = st.waiting;
    const playing = st.playing;
    const prize = Math.floor(t*2*pct/100);
    const cornerBadge = '<span style="background:#dcfce7;color:#15803d;padding:2px 8px;border-radius:999px;font-size:10px;font-weight:900">● '+playing+' Playing · '+waiting+' Waiting</span>';
    return '<div class="mrow"><div class="mrow-top"><span><em>'+waiting+'</em> waiting · 2 PLAYERS · 1 WINNER</span>'+cornerBadge+'</div>'
      +'<div class="mrow-body"><div><small>PRIZE POOL</small><span class="pool-pill">₹'+prize+'</span></div>'
      +'<div style="text-align:center"><span class="ready-pill2">'+(waiting>0?'◔ Waiting':'◔ Ready')+'</span></div>'
      +'<div class="col-r"><small>ENTRY</small><button class="entry-go" onclick="enterTier('+t+')">₹'+t+'</button></div></div></div>';
  }).join('');
}
function startMatchUi(m){
  activeMatchId=m.id; localStorage.setItem('ll_match',activeMatchId);
  socket.emit('match:join_room',activeMatchId);
  handleMatchUpdate(m);
}
async function createMatchWith(fee,code){
  try{ const d=await api('/api/matches',{method:'POST',body:JSON.stringify({userId:user.id,mode:currentMode,entryFee:fee,roomCode:code})}); startMatchUi(d.match); }
  catch(e){ alert(e.message); }
}
async function enterTier(fee){
  if(!user) return openTab('auth');
  const cand=openList.find(m=>m.entryFee===fee && m.creatorId!==user.id && m.status==='open');
  if(cand){
    try{ const d=await api('/api/matches/'+cand.id+'/join',{method:'POST',body:JSON.stringify({userId:user.id})}); return startMatchUi(d.match); }
    catch(e){ /* match was taken: create a fresh one below */ }
  }
  createMatchWith(fee,'');
}
function createMatch(){
  const code=roomCode.value.trim();
  if(!code) return alert('Private room ke liye room code daalo.');
  createMatchWith(Number(roomTier.value),code);
}
async function joinByCode(){
  if(!user) return openTab('auth');
  try{ const d=await api('/api/matches/join-by-code',{method:'POST',body:JSON.stringify({userId:user.id,roomCode:joinCodeInput.value})}); startMatchUi(d.match); }
  catch(e){ alert(e.message); }
}
async function leaveMatch(){ if(!activeMatchId) return; try{ const d=await api('/api/matches/'+activeMatchId+'/leave',{method:'POST',body:JSON.stringify({userId:user.id})}); handleMatchUpdate(d.match); }catch(e){ alert(e.message); } }
function leaveActive(){
  if(!currentMatch || currentMatch.status!=='active') return leaveMatch();
  if(confirm('Match chhod dein?')) leaveMatch();
}
async function refreshGame(){ if(!activeMatchId) return; try{ const d=await api('/api/matches/'+activeMatchId); handleMatchUpdate(d.match); }catch(e){} }

// ---------- result popup ----------
function showResultPopup(m){
  const cScore = m.scores?.[m.creatorId]?.totalScore || 0;
  const jScore = m.scores?.[m.joinerId]?.totalScore || 0;
  resTitle.textContent = m.status==='refunded_draw' ? 'Match Draw (Fee Refunded)' : (m.status==='expired_refunded' ? 'No Opponent (Auto Refunded)' : (m.status==='cancelled_refunded' ? 'Match Cancelled (Refunded)' : (m.winnerId===user.id ? 'You Won! ₹'+(m.winnerPrize||0) : 'Match Over')));
  resSub.textContent = m.status==='completed' ? 'Final Score Card' : m.status;
  resP1Img.src = m.creatorAvatar || AVATAR_FB;
  resP1Name.textContent = m.creatorName || 'Player 1';
  resP1Score.textContent = 'Score: ' + cScore;
  resP2Img.src = m.joinerAvatar || AVATAR_FB;
  resP2Name.textContent = m.joinerName || 'Player 2';
  resP2Score.textContent = 'Score: ' + jScore;
  if(m.status==='completed'){ if(m.winnerId===user.id) SFX.win(); else SFX.lose(); }
  resultPopup.style.display = 'flex';
}
function closeResultPopup(){ resultPopup.style.display = 'none'; openTab('home'); }

// ---------- match state machine ----------
function handleMatchUpdate(m){
  if(!user||!m) return;
  if(m.serverNow) timeOffset = m.serverNow - Date.now();
  if(m.id !== activeMatchId) return;
  currentMatch = m;
  backToMatch.style.display = m.status==='active' ? 'block' : 'none';
  if(m.status==='open'){
    lobImg1.src = user.avatar || AVATAR_FB; lobName1.textContent = user.name;
    lobImg2.src = AVATAR_FB; lobName2.textContent = 'Searching...';
    lobFee.textContent = m.entryFee; matchPoolText.textContent = prizeOf(m);
    lobMode.textContent = SHORT_MODE[m.mode] || '';
    waitCodeText.textContent = m.isPrivate ? ('Room Code: ' + m.roomCode) : 'Waiting for opponent...';
    openTab('matching');
    return;
  }
  if(m.status==='active'){
    if(countdownDoneForMatch!==m.id){
      countdownDoneForMatch=m.id;
      const iAmC = m.creatorId===user.id;
      fndImg1.src = user.avatar || (iAmC?m.creatorAvatar:m.joinerAvatar) || AVATAR_FB; fndName1.textContent = user.name;
      fndImg2.src = (iAmC?m.joinerAvatar:m.creatorAvatar) || AVATAR_FB; fndName2.textContent = (iAmC?m.joinerName:m.creatorName) || 'Opponent';
      fndPool.textContent = prizeOf(m); fndMode.textContent = SHORT_MODE[m.mode] || '';
      openTab('countdown');
      let n=3; cdNum.textContent=n;
      const iv=setInterval(()=>{ n--; if(n<=0){ clearInterval(iv); if(currentMatch && currentMatch.status==='active'){ renderGame(currentMatch); openTab('game'); } } else cdNum.textContent=n; },1000);
    } else { renderGame(m); }
    return;
  }
  if(['completed','refunded_draw','cancelled_refunded','expired_refunded'].includes(m.status)){
    activeMatchId=null; localStorage.removeItem('ll_match');
    currentMatch=null; backToMatch.style.display='none'; clearInterval(turnTick); clearInterval(pingT); refreshUser();
    showResultPopup(m);
    openTab('home');
  }
}
socket.on('match:update', handleMatchUpdate);
socket.on('connect', ()=>{ if(activeMatchId) socket.emit('match:join_room', activeMatchId); });

// ---------- board ----------
function relRC(seat,rel,view){
  let r,c;
  if(rel<=50){ const g=(START[seat]+rel)%52; r=TRACK[g][0]; c=TRACK[g][1]; }
  else if(rel<=55){ const k=rel-51; if(seat==='A'){ r=13-k; c=7; } else { r=1+k; c=7; } }
  else return null;
  if(view==='B'){ r=14-r; c=14-c; }
  return [r,c];
}
function cellCls(r,c){
  let k='';
  if(r===7&&c>=1&&c<=5) k='c-red'; else if(r===7&&c>=9&&c<=13) k='c-yellow';
  else if(c===7&&r>=1&&r<=5) k='c-green'; else if(c===7&&r>=9&&r<=13) k='c-blue';
  else if(r===6&&c===1) k='c-red'; else if(r===1&&c===8) k='c-green';
  else if(r===8&&c===13) k='c-yellow'; else if(r===13&&c===6) k='c-blue';
  if(STAR_CELLS[r+','+c]) k+=' star';
  return k;
}
function inBase(r,c){ return (r<=5||r>=9)&&(c<=5||c>=9); }
function inCentre(r,c){ return r>=6&&r<=8&&c>=6&&c<=8; }

function renderGame(m){
  if(rgMatchId!==m.id){ rgMatchId=m.id; diceVal={}; lastRollAt=0; lastMoveAt=0; clearInterval(pingT); measurePing(); pingT=setInterval(measurePing,5000); }
  const meId=user.id, iAmC=meId===m.creatorId, mySeat=iAmC?'A':'B', oppSeat=iAmC?'B':'A';
  const oppId=iAmC?m.joinerId:m.creatorId;
  const oppNm=(iAmC?m.joinerName:m.creatorName)||'Opponent';
  const sc=(m.scores&&m.scores[meId])||{totalScore:0,turnsPlayed:0,gotisHome:0};
  const osc=(m.scores&&m.scores[oppId])||{totalScore:0,turnsPlayed:0,gotisHome:0};
  const activeTurn=m.currentTurnUserId||m.creatorId;
  const myTurn=activeTurn===meId;
  const pend=m.pending;
  const myPending=!!(pend && pend.userId===meId && m.status==='active');
  const movable=myPending?pend.movable:[];
  const myT=(m.tokens&&m.tokens[meId])||[], opT=(m.tokens&&m.tokens[oppId])||[];
  const lm=m.lastMove;

  gPool.textContent=prizeOf(m);
  meName.textContent=user.name; oppName.textContent=oppNm;
  meImg.src=user.avatar||(iAmC?m.creatorAvatar:m.joinerAvatar)||AVATAR_FB;
  oppImg.src=(iAmC?m.joinerAvatar:m.creatorAvatar)||AVATAR_FB;
  const maxSkips=m.mode==='classic_4goti'?1:3;
  const hearts=(id)=>{ const used=(m.skips&&m.skips[id])||0; let h=''; for(let i=0;i<maxSkips;i++) h+='<span class="hrt'+(i<used?' lost':'')+'">♥</span>'; return h; };
  meHearts.innerHTML=hearts(meId); oppHearts.innerHTML=hearts(oppId);

  // goti placement
  const cellMap={}; let homeMe=0, homeOpp=0;
  myT.forEach((rel,i)=>{ const p=relRC(mySeat,rel,mySeat); if(!p){homeMe++;return;} (cellMap[p.join(',')]=cellMap[p.join(',')]||[]).push({me:1,i:i}); });
  opT.forEach((rel,i)=>{ const p=relRC(oppSeat,rel,mySeat); if(!p){homeOpp++;return;} (cellMap[p.join(',')]=cellMap[p.join(',')]||[]).push({me:0,i:i}); });

  let h='';
  h+='<div class="base b-red"><span class="crown">♛</span></div><div class="base b-yellow"><span class="crown">♛</span></div>';
  h+='<div class="base b-blue"><div class="score-c"><small>Score</small><b>'+sc.totalScore+'</b></div><div class="mover"><span>'+(iAmC?'FIRST':'LAST')+' MOVER</span></div></div>';
  h+='<div class="base b-green"><div class="score-c"><small>Score</small><b>'+osc.totalScore+'</b></div><div class="mover"><span>'+(iAmC?'LAST':'FIRST')+' MOVER</span></div></div>';
  for(let r=0;r<15;r++) for(let c=0;c<15;c++){
    if(inBase(r,c)||inCentre(r,c)) continue;
    const arr=cellMap[r+','+c]||[]; let inner='';
    if(arr.length){
      const n=arr.length, w=(n===1?76:46);
      const mineN=arr.filter(t=>t.me).length, oppN=n-mineN;
      inner='<div class="tks">'+arr.map(t=>{
        const own=t.me?mineN:oppN;
        const mov=t.me && movable.indexOf(t.i)>=0;
        const just=lm && lm.at!==undefined && (Date.now()+timeOffset-lm.at)<1500 && ((t.me&&lm.userId===meId)||(!t.me&&lm.userId===oppId)) && lm.tokenIndex===t.i;
        return '<div class="pawn '+(t.me?'me':'opp')+(own>1?' block':'')+(mov?' movable':'')+(just?' just':'')+'" style="width:'+w+'%;height:'+w+'%"'+(mov?' onclick="moveTok('+t.i+')"':'')+'>'+pawn3DSvg(t.me)+(t.me?'<b>'+(t.i+1)+'</b>':'')+'</div>';
      }).join('')+'</div>';
    }
    h+='<div class="cell '+cellCls(r,c)+'" style="grid-row:'+(r+1)+';grid-column:'+(c+1)+'">'+inner+'</div>';
  }
  let dots=''; for(let i=0;i<homeMe;i++) dots+='<i class="me"></i>'; for(let i=0;i<homeOpp;i++) dots+='<i class="opp"></i>';
  h+='<div class="centre"><div class="home-ic">'+HOUSE+'</div><div class="home-toks">'+dots+'</div></div>';
  board.innerHTML=h;

  // dice + status
  if(m.lastRoll){
    diceVal[m.lastRoll.userId]=m.lastRoll.diceValue;
    if(m.lastRoll.at!==lastRollAt){
      lastRollAt=m.lastRoll.at;
      const el=m.lastRoll.userId===meId?meDice:oppDice; el.classList.remove('rolling'); void el.offsetWidth; el.classList.add('rolling'); SFX.dice();
    }
  }
  if(lm && lm.at!==lastMoveAt){
    lastMoveAt=lm.at;
    SFX.step(lm.dice||1);
    if(lm.captured) SFX.cut();
    if(lm.home) SFX.home();
  }
  meDice.innerHTML=diceFace(diceVal[meId]||1); oppDice.innerHTML=diceFace(diceVal[oppId]||1);
  const canRoll=m.status==='active' && myTurn && !myPending;
  meDice.classList.toggle('ready',canRoll);
  oppStatus.style.visibility=myTurn?'hidden':'visible';
  meStatus.textContent=myTurn?'YOUR TURN':'WAIT';
  meStatus.className='turn-pill'+(myTurn?' mine':'');

  // timers
  clearInterval(turnTick);
  const total=15;
  const dl=(m.turnDeadlines&&m.turnDeadlines[activeTurn])||0;
  const tick=()=>{
    const now=Date.now()+timeOffset;
    if(m.mode==='5_minute' && m.startedAt){
      const left=Math.max(0,5*60*1000-(now-new Date(m.startedAt).getTime()));
      hudModeStat.textContent='◷ '+String(Math.floor(left/60000)).padStart(2,'0')+':'+String(Math.floor((left%60000)/1000)).padStart(2,'0');
    } else if(m.mode==='25_turn'){
      hudModeStat.textContent='Turns left: '+Math.max(0,25-(sc.turnsPlayed||0))+' / '+Math.max(0,25-(osc.turnsPlayed||0));
    } else { hudModeStat.textContent='Classic · '+sc.gotisHome+' / '+osc.gotisHome+' Home'; }
    const left=dl?Math.max(0,(dl-now)/1000):0;
    const act=myTurn?meAv:oppAv, idle=myTurn?oppAv:meAv;
    act.classList.add('active'); idle.classList.remove('active');
    act.style.setProperty('--p',Math.min(100,left/total*100)+'%'); idle.style.setProperty('--p','0%');
    (myTurn?meSecs:oppSecs).textContent=Math.ceil(left)+'s';
  };
  tick(); turnTick=setInterval(tick,200);
}

function rollDice(){
  if(!activeMatchId || !currentMatch) return;
  if(!meDice.classList.contains('ready')) return;
  socket.emit('match:roll',{matchId:activeMatchId,userId:user.id});
}
function moveTok(i){
  if(!activeMatchId) return;
  socket.emit('match:move',{matchId:activeMatchId,userId:user.id,tokenIndex:i});
}

function openAddMoney(){ qrBox.style.display='none'; openTab('addmoney'); }
function setDepAmt(v){ depAmt.value=v; }
function showQrStep(){
  const amt=Number(depAmt.value);
  if(amt<20||amt>100000) return alert('₹20 se ₹1,00,000 ke beech rakhein');
  currentOrderId='TXN'+Math.random().toString(36).slice(2,10).toUpperCase();
  const upiId = (settings.upiId||'ludolona@upi').trim();
  qrOrderId.textContent=currentOrderId; qrPayAmt.textContent=amt; upiIdText.textContent=upiId;
  const upiUri = 'upi://pay?pa='+encodeURIComponent(upiId)+'&pn='+encodeURIComponent('LudoLona')+'&am='+encodeURIComponent(amt.toFixed(2))+'&cu=INR&tr='+encodeURIComponent(currentOrderId);
  qrImg.onerror = function(){ if(settings.qrImage){ qrImg.onerror=null; qrImg.src=settings.qrImage; } };
  qrImg.src = 'https://api.qrserver.com/v1/create-qr-code/?size=240x240&data=' + encodeURIComponent(upiUri);
  qrImg.style.display='block';
  qrBox.style.display='block';
}
async function submitDeposit(){ try{ await api('/api/deposits',{method:'POST',body:JSON.stringify({userId:user.id,amount:depAmt.value,utr:depUtr.value,orderId:currentOrderId})}); alert('Submitted'); depUtr.value=''; refreshUser(); }catch(e){ alert(e.message); } }
async function submitWithdraw(){ try{ await api('/api/withdrawals',{method:'POST',body:JSON.stringify({userId:user.id,amount:wdAmt.value,upiId:wdUpi.value})}); alert('Requested'); wdAmt.value=''; wdUpi.value=''; refreshUser(); }catch(e){ alert(e.message); } }
async function convertWinning(){ const amt=prompt('Amount to convert?'); if(!amt) return; try{ await api('/api/wallet/convert',{method:'POST',body:JSON.stringify({userId:user.id,amount:Number(amt)})}); refreshUser(); }catch(e){ alert(e.message); } }
async function redeemRef(){ try{ const d=await api('/api/wallet/redeem-referral',{method:'POST',body:JSON.stringify({userId:user.id})}); alert('Redeemed ₹'+d.redeemed); refreshUser(); }catch(e){ alert(e.message); } }
function onAvatarFile(e){ const f=e.target.files[0]; if(!f) return; const r=new FileReader(); r.onload=()=>{ avatarData=r.result; pAvatar.src=avatarData; }; r.readAsDataURL(f); }
async function saveProfile(){ try{ const d=await api('/api/user/'+user.id+'/profile',{method:'POST',body:JSON.stringify({name:pName.value,avatar:avatarData})}); user={...user,...d.user}; localStorage.setItem('ll_user',JSON.stringify(user)); avatarData=''; alert('Saved'); }catch(e){ alert(e.message); } }

async function refreshUser(){
  if(!user) return;
  const u=await api('/api/user/'+user.id);
  user={...user,...u}; localStorage.setItem('ll_user',JSON.stringify(user));
  topBal.textContent=user.balance||0; wDep.textContent=user.depositBalance||0; wWin.textContent=user.winningBalance||0;
  wLock.textContent=user.lockedBalance||0; wdAvail.textContent=user.winningBalance||0; wRef.textContent=user.referralEarnings||0;
  refCodeText.textContent=user.referralCode||''; refCount.textContent=user.referralsCount||0;
  pName.value=user.name||''; pAvatar.src=user.avatar||'data:image/svg+xml;utf8,<svg xmlns="http://www.w3.org/2000/svg" width="64" height="64"><rect width="64" height="64" fill="%23cbd5e1"/><text x="32" y="40" font-size="24" text-anchor="middle" fill="%230f172a">U</text></svg>';
  const tgUrl = (settings && settings.telegramUrl) ? settings.telegramUrl : '#';
  const hc = document.getElementById('helpCenterLink');
  if(hc){ hc.href = tgUrl; hc.style.opacity = tgUrl==='#' ? '0.6' : '1'; }
  const fmtDT = iso => { if(!iso) return ''; try{ return new Date(iso).toLocaleString('en-IN',{day:'2-digit',month:'short',year:'numeric',hour:'2-digit',minute:'2-digit'}); }catch(e){ return iso; } };
  const h=await api('/api/user/'+user.id+'/history');
  gameHist.innerHTML=(h.games||[]).map(g=>{
    const modeLabel = MODE_NAMES[g.mode] || g.mode;
    let resLabel = g.status;
    if(g.status==='completed'){ resLabel = g.winnerId===user.id ? ('Won +₹'+(g.winnerPrize||0)) : 'Lost'; }
    else if(g.status==='refunded_draw') resLabel = 'Refunded (Draw)';
    else if(g.status==='expired_refunded') resLabel = 'Refunded (Expired)';
    else if(g.status==='cancelled_refunded') resLabel = 'Refunded (Cancelled)';
    else if(g.status==='open') resLabel = 'Waiting';
    else if(g.status==='active') resLabel = 'Playing';
    const dt = fmtDT(g.settledAt || g.startedAt || g.createdAt);
    return '<div class="row"><b>'+esc(modeLabel)+'</b> · Entry ₹'+g.entryFee+' · <b>'+esc(resLabel)+'</b>'+(dt?' · <small style="color:var(--muted)">'+esc(dt)+'</small>':'')+'</div>';
  }).join('') || '<small style="color:var(--muted)">No games yet</small>';
  depHist.innerHTML=(h.deposits||[]).map(d=>'<div class="row">+₹'+d.amount+' | '+d.status+(d.rejectReason?' ('+esc(d.rejectReason)+')':'')+' | <small style="color:var(--muted)">'+esc(fmtDT(d.createdAt))+'</small></div>').join('') || '<small style="color:var(--muted)">No deposits yet</small>';
  wdHist.innerHTML=(h.withdrawals||[]).map(w=>'<div class="row">-₹'+w.amount+' | '+w.status+(w.rejectReason?' ('+esc(w.rejectReason)+')':'')+' | <small style="color:var(--muted)">'+esc(fmtDT(w.createdAt))+'</small></div>').join('') || '<small style="color:var(--muted)">No withdrawals yet</small>';
  refHist.innerHTML=(h.referrals||[]).map(r=>'<div class="row">Ref +₹'+r.amount+' ('+esc(r.type)+') | <small style="color:var(--muted)">'+esc(fmtDT(r.createdAt))+'</small></div>').join('') || '<small style="color:var(--muted)">No referrals yet</small>';
  return u;
}

async function boot(){
  settings=await api('/api/settings');
  topWalletBtn.style.display=user?'inline-flex':'none';
  topLoginBtn.style.display=user?'none':'inline-block';
  if(user){
    let u; try{ u = await refreshUser(); }catch(e){ if(/User nahi mila/.test(e.message)){ return logout(); } u = user; }
    const resumeId = activeMatchId || u.activeMatchId;
    if(resumeId){
      try{
        const d = await api('/api/matches/'+resumeId);
        if(d.match && (d.match.status==='open' || d.match.status==='active')){
          activeMatchId = d.match.id; localStorage.setItem('ll_match', activeMatchId);
          socket.emit('match:join_room', activeMatchId);
          return handleMatchUpdate(d.match);
        }
      }catch(e){}
      localStorage.removeItem('ll_match'); activeMatchId=null;
    }
    openTab('home');
  } else { openTab('auth'); }
}
boot();
</script></body></html>`);
});

// ---------- ADMIN PANEL (/admin) ----------
app.get('/admin', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>LudoLona Admin</title>
<style>body{font-family:system-ui,sans-serif;background:#0b1120;color:#f1f5f9;max-width:980px;margin:auto;padding:16px}.card{background:#1e293b;padding:14px;border-radius:10px;margin-bottom:12px}input,button{padding:8px 10px;border-radius:6px;border:none;margin:3px}button{background:#22c55e;color:#052e16;font-weight:700;cursor:pointer}.red{background:#ef4444;color:#fff}.gold{background:#facc15;color:#0f172a}.row{border-bottom:1px solid #334155;padding:8px 0;font-size:13px}</style></head><body>
<h2>LudoLona Admin Panel</h2>
<div id="loginBox" class="card"><input id="admUser" placeholder="Username"><input id="admPass" type="password" placeholder="Password"><button onclick="adminLogin()">Login</button></div>
<div id="panelBox" style="display:none">
  <button onclick="loadData()">Refresh</button><button class="red" onclick="logout()">Logout</button>
  <div class="card"><h3>QR & Economy Settings</h3>
    UPI: <input id="sUpi"><br>Telegram: <input id="sTg" style="width:260px"><br>
    Winner %: <input id="sWin" type="number" style="width:70px"><br>
    QR URL: <input id="sQrUrl" style="width:280px"><input type="file" accept="image/*" onchange="onQrFile(event)"><br>
    <img id="qrPreview" style="max-width:160px;display:none;margin-top:6px"><br><button onclick="saveSettings()">Save QR & Settings</button></div>
  <div class="card"><h3>Pending Deposits</h3><div id="depList"></div></div>
  <div class="card"><h3>Pending Withdrawals</h3><div id="wdList"></div></div>
  <div class="card"><h3>Password Reset Requests</h3><div id="pwdList"></div></div>
  <div class="card"><h3>Active Matches</h3><div id="matchList"></div></div>
  <div class="card"><h3>Users</h3><div id="userList"></div></div>
  <div class="card"><h3>Referral Commission Logs</h3><div id="refLogList"></div></div>
</div>
<script>
const esc = s => String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let token=localStorage.getItem('ll_adm')||'',qrData='';
const aApi=(u,o={})=>fetch(u,{headers:{'Content-Type':'application/json','x-admin-token':token},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});
async function adminLogin(){try{token=(await aApi('/api/admin/login',{method:'POST',body:JSON.stringify({username:admUser.value,password:admPass.value})})).token;localStorage.setItem('ll_adm',token);show();}catch(e){alert(e.message);}}
function logout(){token='';localStorage.removeItem('ll_adm');loginBox.style.display='block';panelBox.style.display='none';}
function show(){loginBox.style.display='none';panelBox.style.display='block';loadData();}
function onQrFile(e){const f=e.target.files[0];if(!f)return;const r=new FileReader();r.onload=()=>{qrData=r.result;qrPreview.src=qrData;qrPreview.style.display='block';};r.readAsDataURL(f);}
async function loadData(){try{const db=await aApi('/api/admin/data');
  sUpi.value=db.settings.upiId||'';sTg.value=db.settings.telegramUrl||'';sWin.value=db.settings.winnerPercent||95;qrData=db.settings.qrImage||'';if(qrData){qrPreview.src=qrData;qrPreview.style.display='block';}
  depList.innerHTML=db.deposits.filter(d=>d.status==='pending').map(d=>'<div class="row">'+esc(d.name)+' ('+esc(d.phone)+') ₹'+d.amount+' UTR:'+esc(d.utr)+' <button onclick="act(\\'deposits\\',\\''+d.id+'\\',\\'approve\\')">Approve</button><button class="red" onclick="actReject(\\'deposits\\',\\''+d.id+'\\')">Reject</button></div>').join('')||'<small>None</small>';
  wdList.innerHTML=db.withdrawals.filter(w=>w.status==='pending').map(w=>'<div class="row">'+esc(w.name)+' ('+esc(w.phone)+') ₹'+w.amount+' UPI:'+esc(w.upiId)+' <button onclick="act(\\'withdrawals\\',\\''+w.id+'\\',\\'approve\\')">Approve</button><button class="red" onclick="actReject(\\'withdrawals\\',\\''+w.id+'\\')">Reject</button></div>').join('')||'<small>None</small>';
  pwdList.innerHTML=db.passwordRequests.filter(p=>p.status==='pending').map(p=>'<div class="row">'+esc(p.phone)+' <input id="np_'+p.id+'" placeholder="New password"><button onclick="resolvePwd(\\''+p.id+'\\')">Set & Resolve</button></div>').join('')||'<small>None</small>';
  matchList.innerHTML=db.matches.filter(m=>m.status==='active').map(m=>'<div class="row"><b>'+m.mode+'</b> ₹'+m.entryFee+' '+esc(m.creatorName)+' vs '+esc(m.joinerName)+' <button onclick="resMatch(\\''+m.id+'\\',\\''+m.creatorId+'\\')">'+esc(m.creatorName)+'</button><button onclick="resMatch(\\''+m.id+'\\',\\''+m.joinerId+'\\')">'+esc(m.joinerName)+'</button></div>').join('')||'<small>None</small>';
  userList.innerHTML=db.users.map(u=>{
    return '<div class="row"><b>'+esc(u.name)+'</b> | '+esc(u.phone)+' | Bal: ₹'+(u.balance||0)+' | Lock: ₹'+(u.lockedBalance||0)+' <button onclick="adjWallet(\\''+u.id+'\\',100)">+100</button><button class="red" onclick="toggleBlock(\\''+u.id+'\\','+(!u.blocked)+')">'+(u.blocked?'Unblock':'Block')+'</button></div>';
  }).join('')||'<small>No users</small>';
  refLogList.innerHTML=(db.referralLogs||[]).slice(0,20).map(r=>'<div class="row">'+esc(r.referrerName)+' +₹'+r.amount+' ('+esc(r.type)+' from '+esc(r.fromUserName)+')</div>').join('')||'<small>None</small>';
}catch(e){logout();}}
async function saveSettings(){const qr=sQrUrl.value.trim()||qrData;const d=await aApi('/api/admin/settings',{method:'POST',body:JSON.stringify({upiId:sUpi.value.trim(),telegramUrl:sTg.value.trim(),winnerPercent:Number(sWin.value),qrImage:qr})});qrData=d.settings.qrImage||'';sQrUrl.value='';alert('Saved');loadData();}
async function act(type,id,action){await aApi('/api/admin/'+type+'/'+id,{method:'POST',body:JSON.stringify({action})});loadData();}
async function actReject(type,id){const reason=prompt('Reject reason?')||'';await aApi('/api/admin/'+type+'/'+id,{method:'POST',body:JSON.stringify({action:'reject',reason})});loadData();}
async function resolvePwd(id){await aApi('/api/admin/password-requests/'+id+'/resolve',{method:'POST',body:JSON.stringify({newPassword:document.getElementById('np_'+id).value})});loadData();}
async function resMatch(id,winnerId){const r=await aApi('/api/admin/matches/'+id+'/resolve',{method:'POST',body:JSON.stringify({winnerId})});alert('Prize ₹'+r.prize);loadData();}
async function adjWallet(id,delta){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({delta})});loadData();}
async function toggleBlock(id,blocked){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({blocked})});loadData();}
if(token)show();
</script></body></html>`);
});


app.use((err, req, res, next) => {
  console.error('Server error:', err);
  res.status(err.status || 500).json({ error: err.message || 'Internal server error' });
});

server.listen(PORT, () => console.log(`LudoLona App: http://localhost:${PORT} | Admin: http://localhost:${PORT}/admin`));
