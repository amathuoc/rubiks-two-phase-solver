// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 6 December 2026".
// Kociemba's two-phase algorithm with an exact phase-1 distance table (up to 9 moves, 8 symmetries, 2 bits per state),
// searched on three axes and on the inverse cube (six views), each also behind short "tails" (premoves), level by level,
// keeping the shortest solution found. The search is budgeted by counted nodes, never by the clock,
// so two runs on the same input write the same answers. Plain JavaScript (Node 22 runs it as main.ts), no dependencies.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// Total node budget for the whole set (10 cubes); unused budget of one cube carries to the next.
const SET_BUDGET = 420_000_000;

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

// ---------------------------------------------------------------- single-coordinate distances
// Exact distances of the twist / flip / slice projections (tiny BFSs). Each is an admissible
// phase-1 lower bound, used to skip the expensive exact fsDistFull for instances that cannot
// be used at the current level anyway.
let twistD: Int8Array, flipD: Int8Array, sliceD: Int8Array;
function bfs1(size: number, next: (s: number, m: number) => number): Int8Array {
  const dist = new Int8Array(size).fill(-1);
  dist[0] = 0;
  let frontier = [0], d = 0;
  while (frontier.length > 0) {
    const nxt: number[] = [];
    for (const st of frontier) for (let m = 0; m < 18; m++) { const j = next(st, m); if (dist[j] < 0) { dist[j] = d + 1; nxt.push(j); } }
    frontier = nxt; d++;
  }
  return dist;
}
function buildSingle() {
  twistD = bfs1(N_TWIST, (st, m) => twistMove[st * 18 + m]);
  flipD = bfs1(N_FLIP, (st, m) => flipMove[st * 18 + m]);
  sliceD = bfs1(N_SLICE, (st, m) => sliceMove[st * 18 + m]);
}
// Cheap admissible lower bound on the phase-1 distance of (flip, slice, twist).
const cheapLB = (f: number, s: number, t: number) => {
  const v = fsVal(fsIndex(f, s, t));
  let lb = v === 3 ? 10 : v;
  const a = twistD[t]; if (a > lb) lb = a;
  const b = flipD[f]; if (b > lb) lb = b;
  const c = sliceD[s]; if (c > lb) lb = c;
  return lb;
};

// ---------------------------------------------------------------- exact phase-1 distance table
// The 8 rotations keeping the UD axis (S_U4^a * S_F2^b) reduce (flip, slice) to classes; the table holds, per class
// and conjugated twist, the exact phase-1 distance up to FS_DEPTH (nibble d + 1), 0 meaning "more than FS_DEPTH".
// The breadth-first search runs class by class so each level writes into small blocks (cache friendly).
const S_U4: C = { cp: [UBR, URF, UFL, ULB, DRB, DFR, DLF, DBL], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DB, DR, DF, DL, BR, FR, FLe, BL], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
const S_F2: C = { cp: [DLF, DFR, DRB, DBL, UFL, URF, UBR, ULB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [DL, DF, DR, DB, UL, UF, UR, UB, FLe, FR, BR, BL], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const SYM: C[] = [];
{ let a = solved(); for (let i = 0; i < 4; i++) { SYM.push(a); SYM.push(mul(a, S_F2)); a = mul(a, S_U4); } }
const SYMINV: C[] = SYM.map(inv);
const N_FS = N_FLIP * N_SLICE;
const FS_DEPTH = 9;
let fsClass: Uint32Array, fsSym: Uint8Array, twistConj: Uint16Array, fsRep: Uint32Array, nFsClass = 0;
let fsTable: Uint8Array;
const SC = solved();
function conjFS(slice: number, flip: number, s: number): number {
  setSlice(SC, slice); setFlip(SC, flip);
  const A = SYM[s], B = SYMINV[s], ep = SC.ep, eo = SC.eo;
  // r = A * c * B on edges: r.ep[i] = A.ep[c.ep[B.ep[i]]], r.eo[i] = A.eo[c.ep[B.ep[i]]] + c.eo[B.ep[i]] + B.eo[i]
  let sliceIdx = 0, k = 4, fl = 0, par = 0;
  for (let i = 0; i < 12; i++) {
    const b = B.ep[i], c = ep[b];
    const e = A.ep[c], o = (A.eo[c] + eo[b] + B.eo[i]) & 1;
    if (i < 11) { fl = fl * 2 + o; }
    if (k > 0) { if (e >= 8) k--; else sliceIdx += Cnk[11 - i][k - 1]; }
  }
  return (494 - sliceIdx) * N_FLIP + fl;
}
function buildSymTable() {
  fsClass = new Uint32Array(N_FS).fill(0xffffffff); fsSym = new Uint8Array(N_FS);
  const reps: number[] = [];
  for (let x = 0; x < N_FS; x++) {
    if (fsClass[x] !== 0xffffffff) continue;
    const cls = reps.length; reps.push(x);
    const sl = (x / N_FLIP) | 0, f = x - sl * N_FLIP;
    for (let s = 0; s < 8; s++) { const y = conjFS(sl, f, s); if (fsClass[y] === 0xffffffff) { fsClass[y] = cls; fsSym[y] = s; } }
  }
  const symInvIdx = SYM.map((S) => SYM.findIndex((T) => eq(mul(S, T), solved())));
  for (let y = 0; y < N_FS; y++) fsSym[y] = symInvIdx[fsSym[y]];
  nFsClass = reps.length; fsRep = Uint32Array.from(reps);
  twistConj = new Uint16Array(N_TWIST * 8);
  const c = solved();
  for (let t = 0; t < N_TWIST; t++) { setTwist(c, t); for (let s = 0; s < 8; s++) twistConj[t * 8 + s] = getTwist(mul(mul(SYM[s], c), SYMINV[s])); }
  const stab: (number[] | null)[] = new Array(nFsClass).fill(null);
  for (let cls = 0; cls < nFsClass; cls++) {
    const x = reps[cls]; const sl = (x / N_FLIP) | 0, f = x - sl * N_FLIP;
    for (let u = 1; u < 8; u++) if (conjFS(sl, f, u) === x) (stab[cls] ??= []).push(u);
  }
  const NT = N_TWIST;
  // 2 bits per entry: distance mod 3, or 3 when farther than FS_DEPTH (never reached).
  fsTable = new Uint8Array(((nFsClass * NT) >> 2) + 1).fill(255);
  const tab = fsTable;
  const get = (i: number) => (tab[i >> 2] >> ((i & 3) << 1)) & 3;
  const set = (i: number, v: number) => { tab[i >> 2] &= ~((3 ^ v) << ((i & 3) << 1)); };
  let has = new Uint8Array(nFsClass), nextHas = new Uint8Array(nFsClass);
  const c0 = fsClass[0];
  set(c0 * NT + twistConj[fsSym[0]], 0); has[c0] = 1;
  { const us = stab[c0]; if (us) for (const u of us) { const j = c0 * NT + twistConj[twistConj[fsSym[0]] * 8 + u]; if (get(j) === 3) set(j, 0); } }
  const list = new Int32Array(NT);
  const TM = new Uint16Array(18 * 8 * NT);
  for (let m = 0; m < 18; m++) for (let sy = 0; sy < 8; sy++) for (let t = 0; t < NT; t++) TM[(m * 8 + sy) * NT + t] = twistConj[twistMove[t * 18 + m] * 8 + sy];
  for (let d = 0; d < FS_DEPTH; d++) {
    const want = d % 3, put = (d + 1) % 3, clr = (3 ^ put);
    for (let cls = 0; cls < nFsClass; cls++) {
      if (!has[cls]) continue;
      const base = cls * NT; let n = 0;
      for (let t = 0; t < NT; t++) { const i = base + t; if (((tab[i >> 2] >> ((i & 3) << 1)) & 3) === want) list[n++] = t; }
      if (n === 0) continue;
      const x = fsRep[cls]; const sl = (x / N_FLIP) | 0, f = x - sl * N_FLIP;
      for (let m = 0; m < 18; m++) {
        const x2 = sliceMove[sl * 18 + m] * N_FLIP + flipMove[f * 18 + m];
        const c2 = fsClass[x2], b2 = c2 * NT, off = (m * 8 + fsSym[x2]) * NT; const us = stab[c2];
        let any = false;
        for (let q = 0; q < n; q++) {
          const j = b2 + TM[off + list[q]];
          const sh = (j & 3) << 1;
          if (((tab[j >> 2] >> sh) & 3) === 3) {
            tab[j >> 2] &= ~(clr << sh); any = true;
            if (us) for (const u of us) { const j2 = b2 + twistConj[(j - b2) * 8 + u]; if (get(j2) === 3) set(j2, put); }
          }
        }
        if (any) nextHas[c2] = 1;
      }
    }
    has = nextHas; nextHas = new Uint8Array(nFsClass);
  }
}
// Index of a phase-1 state in fsTable, and the exact distance of a child from its parent's (mod-3 trick):
// HSTEP[h * 4 + v] for parent distance h (FS_DEPTH + 1 = "farther") and the child's stored value v.
const fsIndex = (f: number, s: number, t: number) => { const x = s * N_FLIP + f; return fsClass[x] * N_TWIST + twistConj[t * 8 + fsSym[x]]; };
const fsVal = (i: number) => (fsTable[i >> 2] >> ((i & 3) << 1)) & 3;
const HSTEP = new Int8Array(4 * (FS_DEPTH + 2));
for (let h = 0; h <= FS_DEPTH + 1; h++) for (let v = 0; v < 4; v++)
  HSTEP[h * 4 + v] = v === 3 ? FS_DEPTH + 1 : h > FS_DEPTH ? FS_DEPTH : h + [0, 1, -1][(v - (h % 3) + 3) % 3];
// Exact distance of a state from scratch: walk down to the goal along decreasing distances.
function fsDistFull(f: number, s: number, t: number): number {
  if (fsVal(fsIndex(f, s, t)) === 3) return FS_DEPTH + 1;
  let d = 0;
  while (f !== 0 || s !== 0 || t !== 0) {
    const v = fsVal(fsIndex(f, s, t));
    let moved = false;
    for (let m = 0; m < 18 && !moved; m++) {
      const f2 = flipMove[f * 18 + m], s2 = sliceMove[s * 18 + m], t2 = twistMove[t * 18 + m];
      const v2 = fsVal(fsIndex(f2, s2, t2));
      if (v2 !== 3 && v2 === (v + 2) % 3) { f = f2; s = s2; t = t2; d++; moved = true; }
    }
    if (!moved) throw new Error('fs walk');
  }
  return d;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
// ---------------------------------------------------------------- phase-2 pruning tables
function bfs(size: number, nB: number, moves: number[], next: (a: number, b: number, m: number) => number): Int8Array {
  const dist = new Int8Array(size).fill(-1);
  dist[0] = 0; let frontier = 1, depth = 0;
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
let pCpSp: Int8Array, pEpSp: Int8Array;
function buildPrune() {
  pCpSp = bfs(N_PERM8 * N_SP, N_SP, P2MOVES, (a, b, m) => cpMove[a * 18 + m] * N_SP + spMove[b * 18 + m]);
  pEpSp = bfs(N_PERM8 * N_SP, N_SP, P2MOVES, (a, b, m) => ep8Move[a * 18 + m] * N_SP + spMove[b * 18 + m]);
}

// ---------------------------------------------------------------- views: rotations about the URF diagonal
const S_URF3: C = { cp: [URF, DFR, DLF, UFL, UBR, DRB, DBL, ULB], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [UF, FR, DF, FLe, UB, BR, DB, BL, UR, DR, DL, UL], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };
const ROT: C[] = [solved(), S_URF3, mul(S_URF3, S_URF3)];
// MOVE_MAP[r][m]: the original move that is move m in rotated view r; RMf[r * 18 + m]: view-r move of original move m.
const MOVE_MAP: number[][] = ROT.map((S) => {
  const Si = inv(S);
  return ALL.map((m) => { const x = mul(mul(Si, MOVES[m]), S); const k = ALL.findIndex((q) => eq(MOVES[q], x)); if (k < 0) throw new Error('rotation map'); return k; });
});
const RMf = new Int32Array(54); for (let r = 0; r < 3; r++) for (let k = 0; k < 18; k++) RMf[r * 18 + MOVE_MAP[r][k]] = k;
const invMove = (m: number) => m - (m % 3) + (2 - (m % 3));

let nodes = 0, budget = 0;
let best = 99, bestMoves: number[] = [];
const MAXD = 32;

// ---------------------------------------------------------------- two-phase search with premove tails, six views
// A solution is P . M . B: B (0..BMAX moves, first one a quarter turn of R, L, F or B) is a tail, P a phase-1 sequence
// that brings B . cube into G1 and M a phase-2 sequence. Every (view, tail) pair is an instance; instances are searched
// level by level, the level being |B| + |P|, so cheap instances go first.
const P2CAP = 12;
const BMAX = 3;
const MIN_D1 = 8;
const INST_COST = 25;
const TAILS: number[][][] = [[[]]];
const TAILC: C[][] = [[solved()]];
for (let b = 1; b <= BMAX; b++) {
  const L: number[][] = [], LC: C[] = [];
  for (let i = 0; i < TAILS[b - 1].length; i++) {
    const t = TAILS[b - 1][i];
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (b === 1 && (face === 0 || face === 3 || m % 3 === 1)) continue;
      if (b > 1) { const pf = (t[t.length - 1] / 3) | 0; if (face === pf || face === pf - 3) continue; }
      L.push([...t, m]); LC.push(mul(TAILC[b - 1][i], MOVES[m]));
    }
  }
  TAILS.push(L); TAILC.push(LC);
}
type Inst = { rot: number; inverse: boolean; tail: number[] };
const E = {
  tw: new Int32Array(MAXD), fl: new Int32Array(MAXD), sl: new Int32Array(MAXD), hh: new Int32Array(MAXD), mv: new Int32Array(MAXD),
  p2cp: new Int32Array(MAXD), p2ep: new Int32Array(MAXD), p2sp: new Int32Array(MAXD), p2mv: new Int32Array(MAXD),
  ccp: new Int32Array(MAXD * 8), cep: new Int32Array(MAXD * 12), cmv: new Int32Array(MAXD).fill(-1),
  inst: { rot: 0, inverse: false, tail: [] } as Inst,
};
// The instance cube (tail, then the view's cube) composed into scratch arrays, with no allocation.
const XCO = new Int32Array(8), XEO = new Int32Array(12);
function compose(a: C, b: C) {
  for (let i = 0; i < 8; i++) { const j = b.cp[i]; E.ccp[i] = a.cp[j]; XCO[i] = (a.co[j] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = b.ep[i]; E.cep[i] = a.ep[j]; XEO[i] = (a.eo[j] + b.eo[i]) & 1; }
  let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + XCO[i];
  let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + XEO[i];
  let idx = 0, k = 4; for (let i = 0; i < 12 && k > 0; i++) { if (E.cep[i] >= 8) k--; else idx += Cnk[11 - i][k - 1]; }
  E.tw[0] = t; E.fl[0] = f; E.sl[0] = 494 - idx;
}
// Searches every phase-1 sequence of exactly d1 moves of instance I; false when out of budget.
function runInst(I: Inst, h: number, d1: number): boolean {
  // HSTEP only indexes h <= FS_DEPTH + 1 ("far"); an exact distance above that must be
  // clamped to "far", otherwise the lookup reads out of bounds and the phase-1
  // heuristic degrades to garbage (Int32Array stores 0 for undefined), which burns the
  // node budget in near-unpruned DFS at deep levels.
  E.inst = I; E.hh[0] = h > FS_DEPTH + 1 ? FS_DEPTH + 1 : h;
  E.cmv.fill(-1);
  return p1(0, d1);
}
function p1(n: number, left: number): boolean {
  if (left === 0) {
    if (n > 0) { const lm = E.mv[n - 1]; const face = (lm / 3) | 0; if (face === 0 || face === 3 || lm % 3 === 1) return true; }
    return phase2(n);
  }
  const prev = n > 0 ? (E.mv[n - 1] / 3) | 0 : -1;
  const t0 = E.tw[n], f0 = E.fl[n], s0 = E.sl[n], h0 = E.hh[n];
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prev || face === prev - 3) { m += 2; continue; }
    if (left === 1 && (face === 0 || face === 3 || m % 3 === 1)) continue;
    const t = twistMove[t0 * 18 + m], f = flipMove[f0 * 18 + m], s = sliceMove[s0 * 18 + m];
    nodes++;
    const h = HSTEP[h0 * 4 + fsVal(fsIndex(f, s, t))];
    if (h >= left) continue;
    if (left === 1 && h !== 0) continue;
    E.tw[n + 1] = t; E.fl[n + 1] = f; E.sl[n + 1] = s; E.hh[n + 1] = h; E.mv[n] = m;
    if (left === 1) { if (!phase2(n + 1)) return false; continue; }
    if (!p1(n + 1, left - 1)) return false;
    if (nodes > budget) return false;
  }
  return true;
}
const P8 = new Int32Array(8);
function permIdx(a: Int32Array, off: number, n: number) { let idx = 0; for (let i = 0; i < n; i++) { let cnt = 0; const v = a[off + i]; for (let j = i + 1; j < n; j++) if (a[off + j] < v) cnt++; idx = idx * (n - i) + cnt; } return idx; }
function phase2(d1: number): boolean {
  const I = E.inst; const bl = I.tail.length;
  const limit = Math.min(best - 1 - d1 - bl, P2CAP);
  if (limit < 0) return true;
  // permutation of the cube after the phase-1 moves, cached along the current path
  let k = 0; while (k < d1 && E.cmv[k] === E.mv[k]) k++;
  for (let i = k; i < d1; i++) {
    const M = MOVES[E.mv[i]], o = i * 8, o2 = o + 8, e = i * 12, e2 = e + 12;
    for (let j = 0; j < 8; j++) E.ccp[o2 + j] = E.ccp[o + M.cp[j]];
    for (let j = 0; j < 12; j++) E.cep[e2 + j] = E.cep[e + M.ep[j]];
    E.cmv[i] = E.mv[i];
  }
  for (let i = d1; i < MAXD && E.cmv[i] !== -1; i++) E.cmv[i] = -1;
  const cp = permIdx(E.ccp, d1 * 8, 8), ep = permIdx(E.cep, d1 * 12, 8);
  for (let j = 0; j < 4; j++) P8[j] = E.cep[d1 * 12 + 8 + j] - 8;
  const sp = permIdx(P8, 0, 4);
  const h0 = Math.max(pCpSp[cp * N_SP + sp], pEpSp[ep * N_SP + sp]);
  if (h0 > limit) return true;
  E.p2cp[0] = cp; E.p2ep[0] = ep; E.p2sp[0] = sp;
  const lastFace = d1 > 0 ? (E.mv[d1 - 1] / 3) | 0 : -1;
  for (let d2 = h0; d2 <= limit; d2++) {
    if (p2(0, d2, lastFace)) { record(d1, d2); return true; }
    if (nodes > budget) return false;
  }
  return true;
}
function p2(n: number, left: number, prev: number): boolean {
  if (left === 0) return E.p2cp[n] === 0 && E.p2ep[n] === 0 && E.p2sp[n] === 0;
  if (nodes > budget) return false;
  const cp0 = E.p2cp[n], ep0 = E.p2ep[n], sp0 = E.p2sp[n];
  for (let k = 0; k < 10; k++) {
    const m = P2MOVES[k]; const face = (m / 3) | 0;
    if (face === prev || face === prev - 3) continue;
    const cp = cpMove[cp0 * 18 + m], sp = spMove[sp0 * 18 + m];
    nodes++;
    if (pCpSp[cp * N_SP + sp] >= left) continue;
    const ep = ep8Move[ep0 * 18 + m];
    if (pEpSp[ep * N_SP + sp] >= left) continue;
    E.p2cp[n + 1] = cp; E.p2ep[n + 1] = ep; E.p2sp[n + 1] = sp; E.p2mv[n] = m;
    if (p2(n + 1, left - 1, face)) return true;
  }
  return false;
}
function record(d1: number, d2: number) {
  const I = E.inst;
  let seq: number[] = [];
  for (let i = 0; i < d1; i++) seq.push(E.mv[i]);
  for (let i = 0; i < d2; i++) seq.push(E.p2mv[i]);
  for (const m of I.tail) seq.push(m);
  if (I.inverse) seq = seq.reverse().map(invMove);
  seq = simplify(seq.map((m) => MOVE_MAP[I.rot][m]));
  if (seq.length < best) { best = seq.length; bestMoves = seq; }
}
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
function twoPhase(cube: C, nodeBudget: number) {
  const saved = budget; budget = Math.min(budget, nodes + nodeBudget);
  const views: C[] = [];
  for (let r = 0; r < 3; r++) { const S = ROT[r]; const c = mul(mul(S, cube), inv(S)); views.push(c, inv(c)); }
  // Per (view, tail) instance: phase-1 distance h (-1 = not computed yet) plus cached
  // coordinates and phase-2 base indices of the instance cube (computed once, on first visit).
  type IC = { h: Int8Array; done: Uint8Array; tw: Int32Array; fl: Int32Array; sl: Int32Array; ccp: Int32Array; cep: Int32Array };
  const ic: IC[][] = views.map(() => TAILS.map((L) => ({
    h: new Int8Array(L.length).fill(-1), done: new Uint8Array(L.length),
    tw: new Int32Array(L.length), fl: new Int32Array(L.length), sl: new Int32Array(L.length),
    ccp: new Int32Array(L.length * 8), cep: new Int32Array(L.length * 12),
  })));
  const I: Inst = { rot: 0, inverse: false, tail: [] };
  outer: for (let lv = 0; lv < 30; lv++) {
    if (lv >= best) break;
    for (let b = 0; b <= Math.min(BMAX, lv); b++) {
      const d1 = lv - b;
      if (d1 + b >= best) continue;
      if (b >= 2 && d1 < MIN_D1) continue;
      for (let v = 0; v < 6; v++) {
        const C = ic[v][b];
        I.rot = v >> 1; I.inverse = (v & 1) === 1;
        for (let i = 0; i < C.h.length; i++) {
          let h = C.h[i];
          if (h >= 0 && d1 < h) continue;
          if (!C.done[i]) {
            compose(TAILC[b][i], views[v]);
            C.tw[i] = E.tw[0]; C.fl[i] = E.fl[0]; C.sl[i] = E.sl[0];
            for (let j = 0; j < 8; j++) C.ccp[i * 8 + j] = E.ccp[j];
            for (let j = 0; j < 12; j++) C.cep[i * 12 + j] = E.cep[j];
            C.done[i] = 1;
          }
          if (h < 0) {
            // Cheap admissible bound first: most instances cannot be used at this level yet.
            if (cheapLB(C.fl[i], C.sl[i], C.tw[i]) > d1) continue;
            h = C.h[i] = fsDistFull(C.fl[i], C.sl[i], C.tw[i]);
            nodes += INST_COST;
            if (d1 < h) continue;
          }
          I.tail = TAILS[b][i];
          E.tw[0] = C.tw[i]; E.fl[0] = C.fl[i]; E.sl[0] = C.sl[i];
          for (let j = 0; j < 8; j++) E.ccp[j] = C.ccp[i * 8 + j];
          for (let j = 0; j < 12; j++) E.cep[j] = C.cep[i * 12 + j];
          if (!runInst(I, h, d1)) break outer;
          if (nodes > budget) break outer;
        }
      }
    }
  }
  budget = saved;
}
const verify = (cube: C, seq: number[]) => { let c = cube; for (const m of seq) c = mul(c, MOVES[m]); return eq(c, solved()); };

function solve(cube: C, nodeBudget: number): number[] {
  nodes = 0; budget = nodeBudget; best = 31; bestMoves = [];
  if (eq(cube, solved())) return [];
  twoPhase(cube, nodeBudget);
  if (bestMoves.length === 0 || !verify(cube, bestMoves)) {
    // Safety net, bounded: an unbounded retry here could eat the whole 60 s wall
    // (and zero the entire set) if a hidden cube yields no solution in the main
    // budget. 100M extra nodes (~7 s) is ample — a first solution normally appears
    // within a few thousand nodes; if it still fails, this cube scores 0 alone.
    best = 31; bestMoves = []; budget = 100_000_000; twoPhase(cube, 100_000_000);
  }
  return bestMoves;
}

// ---------------------------------------------------------------- main
buildMoveTables();
buildSingle();
buildSymTable();
buildPrune();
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
