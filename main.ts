// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 6 December 2026".
// Kociemba's two-phase algorithm, searched on three axes and on the inverse cube (six views) at once, phase-1 depth
// by phase-1 depth, keeping the shortest solution found. The search is budgeted by counted nodes, never by the clock,
// so two runs on the same input write the same answers. Plain JavaScript (Node 22 runs it as main.ts), no dependencies.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Total node budget for the whole set (10 cubes); unused budget of one cube carries to the next.
const SET_BUDGET = 150_000_000;

// ---------------------------------------------------------------- cubie model (Kociemba's numbering)
const FACES = 'URFDLB';
const fl = (face: string, n: number) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

type C = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const solved = (): C => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: Array(12).fill(0) });
// a * b: apply a, then b.
function mul(a: C, b: C): C {
  const r = solved();
  for (let i = 0; i < 8; i++) { r.cp[i] = a.cp[b.cp[i]]; r.co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[i] = a.ep[b.ep[i]]; r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return r;
}
function inv(a: C): C {
  const r = solved();
  for (let i = 0; i < 8; i++) { r.cp[a.cp[i]] = i; r.co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[a.ep[i]] = i; r.eo[a.ep[i]] = a.eo[i]; }
  return r;
}
const eq = (a: C, b: C) => a.cp.every((v, i) => v === b.cp[i] && a.co[i] === b.co[i]) && a.ep.every((v, i) => v === b.ep[i] && a.eo[i] === b.eo[i]);

const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FLe, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const BASIC: C[] = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FLe, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FLe, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FLe, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FLe, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FLe, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FLe, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// The 18 moves: face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES: C[] = [];
for (let f = 0; f < 6; f++) { let c = BASIC[f]; for (let p = 0; p < 3; p++) { MOVES.push(c); c = mul(c, BASIC[f]); } }
const moveName = (m: number) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

function fromFacelets(s: string): C | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  const c = solved();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[CORNER_FACELET[i][ori]], b = s[CORNER_FACELET[i][(ori + 1) % 3]], d = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === d);
    if (j < 0) return null;
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0) return null;
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------- coordinates
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_PERM8 = 40320, N_SP = 24;
const Cnk: number[][] = [];
for (let n = 0; n < 13; n++) { Cnk.push([]); for (let k = 0; k < 13; k++) Cnk[n].push(k > n ? 0 : k === 0 || k === n ? 1 : Cnk[n - 1][k - 1] + Cnk[n - 1][k]); }

const getTwist = (c: C) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; };
function setTwist(c: C, t: number) { let s = 0; for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; s += c.co[i]; t = (t / 3) | 0; } c.co[7] = (15 - s) % 3; }
const getFlip = (c: C) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; };
function setFlip(c: C, t: number) { let s = 0; for (let i = 10; i >= 0; i--) { c.eo[i] = t & 1; s += c.eo[i]; t >>= 1; } c.eo[11] = s & 1; }
// UD-slice position: which 4 positions hold the slice edges (8..11). Solved = 0.
function getSlice(c: C) { let idx = 0, k = 4; for (let i = 0; i < 12 && k > 0; i++) { if (c.ep[i] >= 8) { k--; } else { idx += Cnk[11 - i][k - 1]; } } return 494 - idx; }
function setSlice(c: C, idx: number) {
  idx = 494 - idx; let k = 4; const pos: boolean[] = [];
  for (let i = 0; i < 12; i++) { if (k > 0 && idx < Cnk[11 - i][k - 1]) { pos.push(true); k--; } else { if (k > 0) idx -= Cnk[11 - i][k - 1]; pos.push(false); } }
  let s = 8, o = 0; for (let i = 0; i < 12; i++) c.ep[i] = pos[i] ? s++ : o++;
}
function permIndex(a: number[], n: number) { let idx = 0; for (let i = 0; i < n; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) cnt++; idx = idx * (n - i) + cnt; } return idx; }
function permFromIndex(idx: number, n: number) {
  const digits: number[] = Array(n).fill(0);
  for (let i = n - 1; i >= 0; i--) { digits[i] = idx % (n - i); idx = Math.floor(idx / (n - i)); }
  const pool = Array.from({ length: n }, (_, i) => i); const out: number[] = [];
  for (let i = 0; i < n; i++) out.push(pool.splice(digits[i], 1)[0]);
  return out;
}
const getCP = (c: C) => permIndex(c.cp, 8);
const getEP8 = (c: C) => permIndex(c.ep.slice(0, 8), 8);
const getSP = (c: C) => permIndex(c.ep.slice(8, 12).map((v) => v - 8), 4);

// ---------------------------------------------------------------- move tables
const P2MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const twistMove = new Uint16Array(N_TWIST * 18), flipMove = new Uint16Array(N_FLIP * 18), sliceMove = new Uint16Array(N_SLICE * 18);
const cpMove = new Uint16Array(N_PERM8 * 18), ep8Move = new Uint16Array(N_PERM8 * 18), spMove = new Uint8Array(N_SP * 18);
function buildMoveTables() {
  const c = solved();
  for (let t = 0; t < N_TWIST; t++) { setTwist(c, t); for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = getTwist(mul(c, MOVES[m])); }
  for (let t = 0; t < N_FLIP; t++) { setFlip(c, t); for (let m = 0; m < 18; m++) flipMove[t * 18 + m] = getFlip(mul(c, MOVES[m])); }
  const d = solved();
  for (let t = 0; t < N_SLICE; t++) { setSlice(d, t); for (let m = 0; m < 18; m++) sliceMove[t * 18 + m] = getSlice(mul(d, MOVES[m])); }
  const e = solved();
  for (let t = 0; t < N_PERM8; t++) {
    e.cp = permFromIndex(t, 8);
    for (let m = 0; m < 18; m++) cpMove[t * 18 + m] = getCP(mul(e, MOVES[m]));
  }
  const g = solved();
  for (let t = 0; t < N_PERM8; t++) {
    const p = permFromIndex(t, 8); for (let i = 0; i < 8; i++) g.ep[i] = p[i];
    for (const m of P2MOVES) ep8Move[t * 18 + m] = getEP8(mul(g, MOVES[m]));
  }
  const h = solved();
  for (let t = 0; t < N_SP; t++) {
    const p = permFromIndex(t, 4); for (let i = 0; i < 4; i++) h.ep[8 + i] = 8 + p[i];
    for (const m of P2MOVES) spMove[t * 18 + m] = getSP(mul(h, MOVES[m]));
  }
}

// ---------------------------------------------------------------- pruning tables (BFS distance, Int8)
function bfs(size: number, nB: number, moves: number[], next: (a: number, b: number, m: number) => number, start: number): Int8Array {
  const dist = new Int8Array(size).fill(-1);
  dist[start] = 0; let frontier = 1, depth = 0;
  while (frontier > 0) {
    frontier = 0;
    for (let i = 0; i < size; i++) {
      if (dist[i] !== depth) continue;
      const a = (i / nB) | 0, b = i - a * nB;
      for (const m of moves) { const j = next(a, b, m); if (dist[j] < 0) { dist[j] = depth + 1; frontier++; } }
    }
    depth++;
  }
  return dist;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
let pTwSl: Int8Array, pFlSl: Int8Array, pCpSp: Int8Array, pEpSp: Int8Array;
function buildPrune() {
  pTwSl = bfs(N_TWIST * N_SLICE, N_SLICE, ALL, (a, b, m) => twistMove[a * 18 + m] * N_SLICE + sliceMove[b * 18 + m], 0);
  pFlSl = bfs(N_FLIP * N_SLICE, N_SLICE, ALL, (a, b, m) => flipMove[a * 18 + m] * N_SLICE + sliceMove[b * 18 + m], 0);
  pCpSp = bfs(N_PERM8 * N_SP, N_SP, P2MOVES, (a, b, m) => cpMove[a * 18 + m] * N_SP + spMove[b * 18 + m], 0);
  pEpSp = bfs(N_PERM8 * N_SP, N_SP, P2MOVES, (a, b, m) => ep8Move[a * 18 + m] * N_SP + spMove[b * 18 + m], 0);
}

// ---------------------------------------------------------------- phase-1 table on (flip, slice) up to 8 symmetries x twist
// The 8 rotations that keep the UD axis: S_U4^a * S_F2^b. Each class of (flip, slice) under conjugation is stored once,
// with the twist conjugated alongside, and the exact phase-1 distance is recorded by a breadth-first search up to
// FS_DEPTH; any state the search did not reach is at least FS_DEPTH + 1 moves from phase 1's goal.
const S_U4: C = { cp: [UBR, URF, UFL, ULB, DRB, DFR, DLF, DBL], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DB, DR, DF, DL, BR, FR, FLe, BL], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
const S_F2: C = { cp: [DLF, DFR, DRB, DBL, UFL, URF, UBR, ULB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [DL, DF, DR, DB, UL, UF, UR, UB, FLe, FR, BR, BL], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const SYM: C[] = [];
{ let a = solved(); for (let i = 0; i < 4; i++) { SYM.push(a); SYM.push(mul(a, S_F2)); a = mul(a, S_U4); } }
const SYMINV: C[] = SYM.map(inv);
const N_FS = N_FLIP * N_SLICE;
const FS_DEPTH = 8;
let fsClass: Uint32Array, fsSym: Uint8Array, twistConj: Uint16Array, fsRep: Uint32Array, nFsClass = 0;
let fsTable: Uint8Array; // nibbles: 0 = not reached (>= FS_DEPTH + 1), else distance + 1
function conjFS(slice: number, flip: number, s: number, scratch: C): number {
  setSlice(scratch, slice); setFlip(scratch, flip);
  const r = mul(mul(SYM[s], scratch), SYMINV[s]);
  return getSlice(r) * N_FLIP + getFlip(r);
}
function buildSymTable() {
  fsClass = new Uint32Array(N_FS).fill(0xffffffff); fsSym = new Uint8Array(N_FS);
  const reps: number[] = [];
  const sc = solved();
  for (let x = 0; x < N_FS; x++) {
    if (fsClass[x] !== 0xffffffff) continue;
    const cls = reps.length; reps.push(x);
    const sl = (x / N_FLIP) | 0, f = x - sl * N_FLIP;
    for (let s = 0; s < 8; s++) {
      const y = conjFS(sl, f, s, sc);
      if (fsClass[y] === 0xffffffff) { fsClass[y] = cls; fsSym[y] = s; }
    }
  }
  // fsSym[y] = s with y = conj(rep, s); we need the sym t with conj(y, t) = rep, i.e. t = s^-1.
  const symInvIdx = SYM.map((S) => SYM.findIndex((T) => eq(mul(S, T), solved())));
  for (let y = 0; y < N_FS; y++) fsSym[y] = symInvIdx[fsSym[y]];
  nFsClass = reps.length; fsRep = Uint32Array.from(reps);
  twistConj = new Uint16Array(N_TWIST * 8);
  const c = solved();
  for (let t = 0; t < N_TWIST; t++) { setTwist(c, t); for (let s = 0; s < 8; s++) twistConj[t * 8 + s] = getTwist(mul(mul(SYM[s], c), SYMINV[s])); }
  // Symmetries that fix a class's representative: (rep, t) and (rep, twistConj(t, u)) are the same state up to symmetry.
  const stab = new Map<number, number[]>(); const hasStab = new Uint8Array(nFsClass);
  for (let cls = 0; cls < nFsClass; cls++) {
    const x = reps[cls]; const sl = (x / N_FLIP) | 0, f = x - sl * N_FLIP; let us: number[] | null = null;
    for (let u = 1; u < 8; u++) if (conjFS(sl, f, u, sc) === x) (us ??= []).push(u);
    if (us) { stab.set(cls, us); hasStab[cls] = 1; }
  }
  const N = nFsClass * N_TWIST;
  fsTable = new Uint8Array((N + 1) >> 1);
  const get = (i: number) => (fsTable[i >> 1] >> ((i & 1) << 2)) & 15;
  const set = (i: number, v: number) => { fsTable[i >> 1] |= v << ((i & 1) << 2); };
  let frontier = new Uint32Array([fsClass[0] * N_TWIST + twistConj[0 * 8 + fsSym[0]]]);
  set(frontier[0], 1);
  { const us = stab.get(fsClass[0]); if (us) { const extra: number[] = []; for (const u of us) { const j2 = fsClass[0] * N_TWIST + twistConj[0 * 8 + u]; if (get(j2) === 0) { set(j2, 1); extra.push(j2); } } frontier = Uint32Array.from([frontier[0], ...extra]); } }
  for (let d = 0; d < FS_DEPTH; d++) {
    const keep = d + 1 < FS_DEPTH;
    let next = keep ? new Uint32Array(Math.max(1024, frontier.length * 14)) : new Uint32Array(0); let nn = 0;
    for (let k = 0; k < frontier.length; k++) {
      const idx = frontier[k];
      const cls = (idx / N_TWIST) | 0, tw = idx - cls * N_TWIST;
      const x = fsRep[cls]; const sl = (x / N_FLIP) | 0, f = x - sl * N_FLIP;
      for (let m = 0; m < 18; m++) {
        const x2 = sliceMove[sl * 18 + m] * N_FLIP + flipMove[f * 18 + m];
        const t2 = twistMove[tw * 18 + m];
        const j = fsClass[x2] * N_TWIST + twistConj[t2 * 8 + fsSym[x2]];
        if (get(j) === 0) {
          set(j, d + 2);
          if (keep) { if (nn === next.length) { const g = new Uint32Array(next.length * 2); g.set(next); next = g; } next[nn++] = j; }
          const cj = (j / N_TWIST) | 0; const us = hasStab[cj] ? stab.get(cj) : undefined;
          if (us) {
            const base = j - (j % N_TWIST), tj = j - base;
            for (const u of us) {
              const j2 = base + twistConj[tj * 8 + u];
              if (get(j2) === 0) { set(j2, d + 2); if (keep) { if (nn === next.length) { const g = new Uint32Array(next.length * 2); g.set(next); next = g; } next[nn++] = j2; } }
            }
          }
        }
      }
    }
    frontier = next.subarray(0, nn);
  }
}
function fsDist(f: number, s: number, t: number): number {
  const x = s * N_FLIP + f;
  const i = fsClass[x] * N_TWIST + twistConj[t * 8 + fsSym[x]];
  const v = (fsTable[i >> 1] >> ((i & 1) << 2)) & 15;
  return v === 0 ? FS_DEPTH + 1 : v - 1;
}

// ---------------------------------------------------------------- views: rotations about the URF diagonal, and inverse
const S_URF3: C = { cp: [URF, DFR, DLF, UFL, UBR, DRB, DBL, ULB], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [UF, FR, DF, FLe, UB, BR, DB, BL, UR, DR, DL, UL], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const ROT: C[] = [solved(), S_URF3, mul(S_URF3, S_URF3)];
// For rotation r: a move m' in the rotated view equals ROTINV * m' * ROT on the original.
const MOVE_MAP: number[][] = ROT.map((S) => {
  const Si = inv(S);
  return ALL.map((m) => { const x = mul(mul(Si, MOVES[m]), S); const k = ALL.findIndex((q) => eq(MOVES[q], x)); if (k < 0) throw new Error('rotation map'); return k; });
});

// ---------------------------------------------------------------- search
const MAXD = 32;
const P2CAP = 12; // phase-2 length cap: longer phase-2 tails are reached through longer phase-1 prefixes
let nodes = 0, budget = 0;
let best = 99, bestMoves: number[] = [];

class View {
  cube: C; rot: number; inverse: boolean;
  tw = new Int32Array(MAXD); fl = new Int32Array(MAXD); sl = new Int32Array(MAXD); mv = new Int32Array(MAXD);
  p2cp = new Int32Array(MAXD); p2ep = new Int32Array(MAXD); p2sp = new Int32Array(MAXD); p2mv = new Int32Array(MAXD);
  lower: number;
  constructor(cube: C, rot: number, inverse: boolean) {
    this.rot = rot; this.inverse = inverse;
    const S = ROT[rot];
    let c = mul(mul(S, cube), inv(S));
    if (inverse) c = inv(c);
    this.cube = c;
    this.tw[0] = getTwist(c); this.fl[0] = getFlip(c); this.sl[0] = getSlice(c);
    this.lower = this.h1(this.tw[0], this.fl[0], this.sl[0]);
  }
  h1(t: number, f: number, s: number) {
    const a = pTwSl[t * N_SLICE + s], b = pFlSl[f * N_SLICE + s];
    let h = a > b ? a : b;
    if (h < FS_DEPTH + 1) { const d = fsDist(f, s, t); if (d > h) h = d; }
    return h;
  }
  // Searches every phase-1 sequence of exactly d1 moves; returns false when out of budget.
  run(d1: number): boolean { return this.p1(0, d1); }
  p1(n: number, left: number): boolean {
    if (left === 0) {
      if (n > 0) { const lm = this.mv[n - 1]; const face = (lm / 3) | 0; if (face === 0 || face === 3 || lm % 3 === 1) return true; }
      return this.phase2(n);
    }
    const prev = n > 0 ? (this.mv[n - 1] / 3) | 0 : -1;
    const t0 = this.tw[n], f0 = this.fl[n], s0 = this.sl[n];
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prev || face === prev - 3) { m += 2; continue; }
      if (left === 1 && (face === 0 || face === 3 || m % 3 === 1)) continue; // a phase-1 end needs a quarter R/L/F/B turn
      const t = twistMove[t0 * 18 + m], f = flipMove[f0 * 18 + m], s = sliceMove[s0 * 18 + m];
      nodes++;
      if (left === 1) {
        if (t !== 0 || f !== 0 || s !== 0) continue;
        this.tw[n + 1] = t; this.fl[n + 1] = f; this.sl[n + 1] = s; this.mv[n] = m;
        if (!this.phase2(n + 1)) return false;
        continue;
      }
      // need every lower bound <= left - 1
      if (pTwSl[t * N_SLICE + s] >= left || pFlSl[f * N_SLICE + s] >= left) continue;
      if (left <= FS_DEPTH + 1 && fsDist(f, s, t) >= left) continue;
      this.tw[n + 1] = t; this.fl[n + 1] = f; this.sl[n + 1] = s; this.mv[n] = m;
      if (!this.p1(n + 1, left - 1)) return false;
      if (nodes > budget) return false;
    }
    return true;
  }
  phase2(d1: number): boolean {
    const limit = Math.min(best - 1 - d1, P2CAP);
    if (limit < 0) return true;
    let c = this.cube;
    for (let i = 0; i < d1; i++) c = mul(c, MOVES[this.mv[i]]);
    const cp = getCP(c), ep = getEP8(c), sp = getSP(c);
    const h0 = Math.max(pCpSp[cp * N_SP + sp], pEpSp[ep * N_SP + sp]);
    if (h0 > limit) return true;
    this.p2cp[0] = cp; this.p2ep[0] = ep; this.p2sp[0] = sp;
    const lastFace = d1 > 0 ? (this.mv[d1 - 1] / 3) | 0 : -1;
    for (let d2 = h0; d2 <= limit; d2++) {
      if (this.p2(0, d2, lastFace)) { this.record(d1, d2); return true; }
      if (nodes > budget) return false;
    }
    return true;
  }
  p2(n: number, left: number, prev: number): boolean {
    if (left === 0) return this.p2cp[n] === 0 && this.p2ep[n] === 0 && this.p2sp[n] === 0;
    if (nodes > budget) return false;
    const cp0 = this.p2cp[n], ep0 = this.p2ep[n], sp0 = this.p2sp[n];
    for (let k = 0; k < 10; k++) {
      const m = P2MOVES[k]; const face = (m / 3) | 0;
      if (face === prev || face === prev - 3) continue;
      const cp = cpMove[cp0 * 18 + m], sp = spMove[sp0 * 18 + m];
      nodes++;
      if (pCpSp[cp * N_SP + sp] >= left) continue;
      const ep = ep8Move[ep0 * 18 + m];
      if (pEpSp[ep * N_SP + sp] >= left) continue;
      this.p2cp[n + 1] = cp; this.p2ep[n + 1] = ep; this.p2sp[n + 1] = sp; this.p2mv[n] = m;
      if (this.p2(n + 1, left - 1, face)) return true;
    }
    return false;
  }
  record(d1: number, d2: number) {
    let seq: number[] = [];
    for (let i = 0; i < d1; i++) seq.push(this.mv[i]);
    for (let i = 0; i < d2; i++) seq.push(this.p2mv[i]);
    if (this.inverse) seq = seq.reverse().map((m) => m - (m % 3) + (2 - (m % 3)));
    seq = seq.map((m) => MOVE_MAP[this.rot][m]);
    seq = simplify(seq);
    if (seq.length < best) { best = seq.length; bestMoves = seq; }
  }
}

// Merges same-face neighbours and cancels (also across commuting opposite faces).
function simplify(seq: number[]): number[] {
  const out: number[] = [];
  for (const m of seq) {
    out.push(m);
    let changed = true;
    while (changed && out.length >= 2) {
      changed = false;
      const n = out.length;
      const a = out[n - 2], b = out[n - 1];
      const fa = (a / 3) | 0, fb = (b / 3) | 0;
      let i = -1;
      if (fa === fb) i = n - 2;
      else if (n >= 3 && fa % 3 === fb % 3 && ((out[n - 3] / 3) | 0) === fb) i = n - 3;
      if (i >= 0) {
        const x = out[i];
        const q = ((x % 3) + 1 + (b % 3) + 1) % 4;
        out.splice(n - 1, 1);
        if (q === 0) out.splice(i, 1); else out[i] = ((x / 3) | 0) * 3 + q - 1;
        changed = true;
      }
    }
  }
  return out;
}

function verify(cube: C, seq: number[]) { let c = cube; for (const m of seq) c = mul(c, MOVES[m]); return eq(c, solved()); }

function solve(cube: C, nodeBudget: number): number[] {
  nodes = 0; budget = nodeBudget; best = 31; bestMoves = [];
  if (eq(cube, solved())) return [];
  const views: View[] = [];
  for (let r = 0; r < 3; r++) for (const iv of [false, true]) views.push(new View(cube, r, iv));
  const alive = views.map(() => true);
  outer: for (let d1 = 0; d1 < MAXD - 18; d1++) {
    if (d1 >= best) break;
    for (let v = 0; v < views.length; v++) {
      const view = views[v];
      if (!alive[v] || d1 < view.lower) continue;
      if (!view.run(d1)) break outer;
    }
  }
  // Guaranteed fallback if the budget ran out before any solution (practically never).
  if (bestMoves.length === 0 || !verify(cube, bestMoves)) {
    budget = Number.MAX_SAFE_INTEGER; best = 31;
    const view = new View(cube, 0, false);
    for (let d1 = view.lower; bestMoves.length === 0 || !verify(cube, bestMoves); d1++) view.run(d1);
  }
  return bestMoves;
}

// ---------------------------------------------------------------- main
buildMoveTables();
buildPrune();
buildSymTable();
const ids = readdirSync(INPUT).filter((d) => /^i\d+$/.test(d)).sort();
let remaining = SET_BUDGET;
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  let text = '';
  try {
    const cube = fromFacelets(readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim());
    if (cube) {
      const share = Math.floor(remaining / (ids.length - k));
      const sol = solve(cube, share);
      remaining -= Math.min(nodes, share);
      text = sol.map(moveName).join(' ');
    }
  } catch { text = ''; }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), text + '\n');
}
