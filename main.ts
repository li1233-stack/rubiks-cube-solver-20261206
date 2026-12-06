// Rubik's Cube solver: an original implementation of Kociemba's two-phase
// algorithm, written from the algorithm itself.
//
// How it works:
//   Phase 1 (IDA*) drives the cube into the subgroup G1 (all corners and
//   edges oriented, the four UD-slice edges back in the slice) using the
//   three phase-1 coordinates twist / flip / slice and their pruning
//   tables.  Phase 2 (IDA*) then solves inside G1 with the ten moves
//   U,U2,U',D,D2,D',R2,L2,F2,B2, using corner-permutation, edge-permutation
//   and slice-permutation coordinates and their pruning tables.
//   Many phase-1 solutions are enumerated (at the minimal phase-1 depth
//   and one deeper) and each is finished in phase 2; the shortest total
//   wins.  All pruning tables are generated at run time from the move
//   tables by breadth-first search.
//
// Determinism: every search is bounded by fixed node counts, never by the
// wall clock, so two runs produce identical bytes.
//
// Usage: node main.ts  (reads /input/<id>/cube.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, as the kit's local grader does).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF
// DL DB FR FL BL BR (0..11).  The six quarter-turn face moves below are the
// standard mathematical definition of a face turn (the same tables every
// Kociemba-style solver uses): cp/ep say where each cubie comes from,
// co/eo how its orientation changes.
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7;
const FR = 8, FL = 9, BL = 10, BR = 11;

const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Move a followed by move b, as one combined move table.
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 moves: index = face * 3 + power, faces U R F D L B, power 0 = 90
// degrees clockwise, 1 = 180, 2 = 270 (counter-clockwise quarter).
const MOVE18 = [];
for (let f = 0; f < 6; f++) {
  MOVE18.push(BASIC[f]);
  MOVE18.push(composeMove(BASIC[f], BASIC[f]));
  MOVE18.push(composeMove(MOVE18[f * 3 + 1], BASIC[f]));
}
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// Phase-2 moves (the subgroup G1 generators), as indices into MOVE18.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const IN_P2 = new Uint8Array(18);
for (const m of P2_MOVES) IN_P2[m] = 1;

// Moves allowed after a move on face `last` (0..5, 6 = none yet): no move on
// the same face, and opposite faces only in the order U D, R L, F B — the
// two orders of a commuting pair reach the same cube, so one suffices.
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const ms = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) ms.push(f * 3 + p);
  }
  NEXT1.push(ms);
  const ks = [];
  for (let k = 0; k < 10; k++) {
    const f = (P2_MOVES[k] / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) ks.push(k);
  }
  NEXT2.push(ks);
}

// Facelet layout (Kociemba order U R F D L B, nine facelets each).
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACE_IDX = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };

// Parse a 54-letter facelet string into cubie form.
function fromFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    // The orientation is the position (0..2) holding the U/D-coloured
    // facelet; the cubie is then identified by the three colours read in
    // order starting from that position.
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const f0 = s[CORNER_FACELET[i][ori]], f1 = s[CORNER_FACELET[i][(ori + 1) % 3]], f2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = 0;
    for (; j < 8; j++) {
      const c = CORNER_COLOR[j];
      if (c[0] === f0 && c[1] === f1 && c[2] === f2) break;
    }
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const f0 = s[EDGE_FACELET[i][0]], f1 = s[EDGE_FACELET[i][1]];
    let j = 0;
    for (; j < 12; j++) {
      const c = EDGE_COLOR[j];
      if ((c[0] === f0 && c[1] === f1) || (c[0] === f1 && c[1] === f0)) break;
    }
    ep[i] = j;
    eo[i] = EDGE_COLOR[j][0] === f0 ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// Apply move-table mv to cubie state st in place (arrays are reused).
function applyMoveInPlace(st, mv) {
  const { cp, co, ep, eo } = st;
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = cp[mv.cp[i]]; nco[i] = (co[mv.cp[i]] + mv.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = ep[mv.ep[i]]; neo[i] = (eo[mv.ep[i]] + mv.eo[i]) % 2; }
  st.cp = ncp; st.co = nco; st.ep = nep; st.eo = neo;
}

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Binomial coefficients C[n][k] for n <= 12.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}

function permToIndex(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}

function indexToPerm(idx, n, out) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  let m = n;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    out[i] = avail[q];
    for (let j = q; j < m - 1; j++) avail[j] = avail[j + 1];
    m--;
    idx -= q * f;
  }
}

// Corner twist: base-3 number of co[0..6] (co[7] follows from the sum).
function twistIndex(co) {
  let idx = 0;
  for (let i = 6; i >= 0; i--) idx = idx * 3 + co[i];
  return idx;
}
function twistToCo(idx, co) {
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = idx % 3; sum += co[i]; idx = (idx / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}

// Edge flip: bits of eo[0..10] (eo[11] follows from the parity).
function flipIndex(eo) {
  let idx = 0;
  for (let i = 10; i >= 0; i--) idx = (idx << 1) | eo[i];
  return idx;
}
function flipToEo(idx, eo) {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = idx & 1; sum += eo[i]; idx >>= 1; }
  eo[11] = sum % 2;
}

// UD-slice coordinate: positions of the four slice edges (FR FL BL BR,
// edge indices 8..11) among the twelve edge slots, as a combination index.
// Solved (positions 8,9,10,11) is index 494.
const SLICE_SOLVED = 494;
function sliceIndex(ep) {
  let idx = 0, k = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { idx += CNK[i][k + 1]; k++; }
  }
  return idx;
}
function sliceToPositions(idx, out) {
  let k = 4, x = idx;
  for (let pos = 11; pos >= 0 && k > 0; pos--) {
    if (CNK[pos][k] <= x) { out[k - 1] = pos; x -= CNK[pos][k]; k--; }
  }
}

// Phase-2 coordinates: corner permutation (0..40319), permutation of the
// eight U/D edges (0..40319), permutation of the four slice edges (0..23).
function cpIndex(cp) { return permToIndex(cp, 8); }
function ep8Index(ep) { return permToIndex(ep.slice(0, 8), 8); }
function spIndex(ep) { return permToIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4); }

// ---------------------------------------------------------------- move tables
// Each move table maps (coordinate, move) -> new coordinate.  They are built
// by taking a representative cube for every coordinate value, applying the
// move, and reading the coordinate back.

function buildTwistMove() {
  const t = new Int32Array(2187 * 18);
  const co = new Array(8), idCp = [0, 1, 2, 3, 4, 5, 6, 7], idEp = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const zCo = [0, 0, 0, 0, 0, 0, 0, 0], zEo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let v = 0; v < 2187; v++) {
    twistToCo(v, co);
    for (let m = 0; m < 18; m++) {
      const st = { cp: idCp, co: co.slice(), ep: idEp, eo: zEo };
      applyMoveInPlace(st, MOVE18[m]);
      t[v * 18 + m] = twistIndex(st.co);
    }
  }
  return t;
}

function buildFlipMove() {
  const t = new Int32Array(2048 * 18);
  const eo = new Array(12), idCp = [0, 1, 2, 3, 4, 5, 6, 7], idEp = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const zCo = [0, 0, 0, 0, 0, 0, 0, 0];
  for (let v = 0; v < 2048; v++) {
    flipToEo(v, eo);
    for (let m = 0; m < 18; m++) {
      const st = { cp: idCp, co: zCo, ep: idEp, eo: eo.slice() };
      applyMoveInPlace(st, MOVE18[m]);
      t[v * 18 + m] = flipIndex(st.eo);
    }
  }
  return t;
}

function buildSliceMove() {
  const t = new Int32Array(495 * 18);
  const pos = new Array(4), zCo = [0, 0, 0, 0, 0, 0, 0, 0], zEo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const idCp = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let v = 0; v < 495; v++) {
    sliceToPositions(v, pos);
    const ep = new Array(12);
    let k = 0;
    for (let i = 0; i < 12; i++) ep[i] = -1;
    for (let i = 0; i < 4; i++) ep[pos[i]] = 8 + i;
    let e = 0;
    for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = e++;
    for (let m = 0; m < 18; m++) {
      const st = { cp: idCp, co: zCo, ep: ep.slice(), eo: zEo };
      applyMoveInPlace(st, MOVE18[m]);
      t[v * 18 + m] = sliceIndex(st.ep);
    }
  }
  return t;
}

function buildCpMove() {
  const t = new Int32Array(40320 * 10);
  const cp = new Array(8), idEp = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const zCo = [0, 0, 0, 0, 0, 0, 0, 0], zEo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let v = 0; v < 40320; v++) {
    indexToPerm(v, 8, cp);
    for (let k = 0; k < 10; k++) {
      const st = { cp: cp.slice(), co: zCo, ep: idEp, eo: zEo };
      applyMoveInPlace(st, MOVE18[P2_MOVES[k]]);
      t[v * 10 + k] = cpIndex(st.cp);
    }
  }
  return t;
}

function buildEpMove() {
  const t = new Int32Array(40320 * 10);
  const p = new Array(8), idCp = [0, 1, 2, 3, 4, 5, 6, 7];
  const zCo = [0, 0, 0, 0, 0, 0, 0, 0], zEo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let v = 0; v < 40320; v++) {
    indexToPerm(v, 8, p);
    const ep = p.concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) {
      const st = { cp: idCp, co: zCo, ep: ep.slice(), eo: zEo };
      applyMoveInPlace(st, MOVE18[P2_MOVES[k]]);
      t[v * 10 + k] = ep8Index(st.ep);
    }
  }
  return t;
}

function buildSpMove() {
  const t = new Int32Array(24 * 10);
  const p = new Array(4), idCp = [0, 1, 2, 3, 4, 5, 6, 7];
  const zCo = [0, 0, 0, 0, 0, 0, 0, 0], zEo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let v = 0; v < 24; v++) {
    indexToPerm(v, 4, p);
    const ep = [0, 1, 2, 3, 4, 5, 6, 7, p[0] + 8, p[1] + 8, p[2] + 8, p[3] + 8];
    for (let k = 0; k < 10; k++) {
      const st = { cp: idCp, co: zCo, ep: ep.slice(), eo: zEo };
      applyMoveInPlace(st, MOVE18[P2_MOVES[k]]);
      t[v * 10 + k] = spIndex(st.ep);
    }
  }
  return t;
}

// ---------------------------------------------------------------- pruning tables
// Combined-coordinate pruning tables, built by breadth-first search from the
// solved coordinate.  A combined table is far stronger than the max of the
// single-coordinate tables, because it captures how the coordinates interact:
//   phase 1: (flip, slice) and (twist, slice) — 2048x495 and 2187x495;
//   phase 2: (corner perm, slice perm) and (edge perm, slice perm) —
//   40320x24 each.  All eighteen moves feed the phase-1 BFS (U/D moves
//   permute edges among the U/D slots, so they do change the coordinates).
function buildCombined(moveA, nA, moveB, nB, stride, moves, solvedA, solvedB) {
  const n = nA * nB;
  const prun = new Int8Array(n).fill(-1);
  const start = solvedA * nB + solvedB;
  prun[start] = 0;
  const queue = new Int32Array(n);
  let qh = 0, qt = 0;
  queue[qt++] = start;
  while (qh < qt) {
    const s = queue[qh++];
    const a = (s / nB) | 0;
    const b = s - a * nB;
    const d = prun[s] + 1;
    const baseA = a * stride, baseB = b * stride;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const ns = moveA[baseA + m] * nB + moveB[baseB + m];
      if (prun[ns] === -1) { prun[ns] = d; queue[qt++] = ns; }
    }
  }
  if (qt !== n) throw new Error(`combined pruning table incomplete: ${qt}/${n}`);
  return prun;
}

let TW_M, FL_M, SL_M, CP_M, EP_M, SP_M;
let SL_FL, SL_TW, CP_SL, EP_SL;

function initTables() {
  TW_M = buildTwistMove();
  FL_M = buildFlipMove();
  SL_M = buildSliceMove();
  CP_M = buildCpMove();
  EP_M = buildEpMove();
  SP_M = buildSpMove();
  // U/D moves permute edges among the U/D slots, so they do change the
  // phase-1 coordinates: the phase-1 BFS needs all eighteen moves.
  const P1_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  SL_FL = buildCombined(FL_M, 2048, SL_M, 495, 18, P1_MOVES, 0, SLICE_SOLVED);
  SL_TW = buildCombined(TW_M, 2187, SL_M, 495, 18, P1_MOVES, 0, SLICE_SOLVED);
  const P2_ALL = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
  CP_SL = buildCombined(CP_M, 40320, SP_M, 24, 10, P2_ALL, 0, 0);
  EP_SL = buildCombined(EP_M, 40320, SP_M, 24, 10, P2_ALL, 0, 0);
}

// ---------------------------------------------------------------- search
// Work budgets, in nodes (counted search steps).  Fixed numbers, never the
// clock, so the output is identical on every run.
const NODE_CAP_PER_CUBE = 40000000; // total nodes across all searches of a cube
const ENUM_NODES_PER_DEPTH = 30000000; // nodes allowed to enumerate phase-1 solutions at one depth
const P1_MAX_SOLUTIONS = 1000000;    // phase-1 solutions collected per depth
const P2_ATTEMPT_CAP = 1000000;    // nodes allowed for one phase-2 attempt

let nodes = 0;          // nodes used by this cube so far
let nodeCap = 0;        // per-cube cap (NODE_CAP_PER_CUBE)
let aborted = false;    // set when the per-cube cap is hit
let p2Abort = false;    // set when one phase-2 attempt hits its own cap
let p2AttemptStart = 0;
let enumLimit = 0;      // node count at which the current phase-1 enumeration stops
let enumAbort = false;  // set when the enumeration hits enumLimit

let p1List = [];        // move arrays (MOVE18 indices) of phase-1 solutions
let p1Max = 0;
let p1Target = 0;
const path1 = new Int8Array(16);

function p1Heuristic(tw, fl, sl) {
  const a = SL_FL[fl * 495 + sl], b = SL_TW[tw * 495 + sl];
  return a > b ? a : b;
}

// Depth-first phase-1 search for solutions of exactly p1Target moves.
// Collects up to p1Max solutions into p1List.  A solution whose last move
// is itself a phase-2 move is not collected: dropping that move gives a
// shorter phase-1 solution for the same total, already covered at the
// shallower depth.
function dfs1(tw, fl, sl, depthLeft, lastFace) {
  if (aborted || enumAbort || p1List.length >= p1Max) return;
  if (++nodes > nodeCap) { aborted = true; return; }
  if (nodes > enumLimit) { enumAbort = true; return; }
  const h = p1Heuristic(tw, fl, sl);
  if (h > depthLeft) return;
  if (depthLeft === 0) {
    if (h === 0 && (p1Target === 0 || !IN_P2[path1[p1Target - 1]])) p1List.push(Array.from(path1.subarray(0, p1Target)));
    return;
  }
  const base = p1Target - depthLeft;
  const next = NEXT1[lastFace];
  for (let i = 0; i < next.length; i++) {
    const m = next[i];
    path1[base] = m;
    dfs1(TW_M[tw * 18 + m], FL_M[fl * 18 + m], SL_M[sl * 18 + m], depthLeft - 1, (m / 3) | 0);
    if (aborted || enumAbort || p1List.length >= p1Max) return;
  }
}

function p2Heuristic(cp, ep, sp) {
  const a = CP_SL[cp * 24 + sp], b = EP_SL[ep * 24 + sp];
  return a > b ? a : b;
}

let p2Target = 0;
const path2 = new Int8Array(20);

// Depth-first phase-2 search for a solution of exactly p2Target moves.
// Returns true and leaves the moves in path2[0..p2Target) on success.
// No allocation in the hot loop: moves are tried in a fixed order.
function dfs2(cp, ep, sp, depthLeft, lastFace) {
  if (p2Abort || aborted) return false;
  if (++nodes > nodeCap) { aborted = true; return false; }
  if (nodes - p2AttemptStart > P2_ATTEMPT_CAP) { p2Abort = true; return false; }
  const h = p2Heuristic(cp, ep, sp);
  if (h > depthLeft) return false;
  if (depthLeft === 0) return h === 0;
  const base = p2Target - depthLeft;
  const next = NEXT2[lastFace];
  for (let i = 0; i < next.length; i++) {
    const k = next[i];
    const m = P2_MOVES[k];
    const ncp = CP_M[cp * 10 + k], nep = EP_M[ep * 10 + k], nsp = SP_M[sp * 10 + k];
    if (p2Heuristic(ncp, nep, nsp) > depthLeft - 1) continue;
    path2[base] = m;
    if (dfs2(ncp, nep, nsp, depthLeft - 1, (m / 3) | 0)) return true;
    if (p2Abort || aborted) return false;
  }
  return false;
}

// Shortest phase-2 solution up to maxDepth moves (iterative deepening),
// or null if none fits / the attempt budget runs out.
function solvePhase2(cp, ep, sp, maxDepth) {
  const lb = p2Heuristic(cp, ep, sp);
  for (let d = lb; d <= maxDepth; d++) {
    p2Target = d;
    p2Abort = false;
    p2AttemptStart = nodes;
    if (dfs2(cp, ep, sp, d, 6)) return Array.from(path2.subarray(0, d));
    if (aborted) return null;
  }
  return null;
}

// Replay a phase-1 move list on a cubie state and read the phase-2
// coordinates of the resulting cube.
function phase2StateOf(st0, moves) {
  const st = { cp: st0.cp.slice(), co: st0.co.slice(), ep: st0.ep.slice(), eo: st0.eo.slice() };
  for (const m of moves) applyMoveInPlace(st, MOVE18[m]);
  return { cp: cpIndex(st.cp), ep: ep8Index(st.ep), sp: spIndex(st.ep) };
}

function verifySolved(st0, moves) {
  const st = { cp: st0.cp.slice(), co: st0.co.slice(), ep: st0.ep.slice(), eo: st0.eo.slice() };
  for (const m of moves) applyMoveInPlace(st, MOVE18[m]);
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}

// Solve one cube.  Returns the move list (MOVE18 indices).
//
// Strategy: phase 1 by iterative deepening from its lower bound to depth
// 12; at each depth, enumerate phase-1 solutions and finish each in phase
// 2, keeping the shortest total.  Only a total shorter than the best so
// far is accepted, so phase-2 searches stay shallow as the best improves.
function solveCube(facelets) {
  const st0 = fromFacelets(facelets);
  const tw0 = twistIndex(st0.co), fl0 = flipIndex(st0.eo), sl0 = sliceIndex(st0.ep);
  nodes = 0;
  nodeCap = NODE_CAP_PER_CUBE;
  aborted = false;

  let best = null, bestLen = 99;

  const lb1 = p1Heuristic(tw0, fl0, sl0);
  for (let d1 = lb1; d1 <= 12 && !aborted; d1++) {
    if (d1 >= bestLen) break;
    if (bestLen <= 18) break;
    p1List = []; p1Max = P1_MAX_SOLUTIONS; p1Target = d1;
    enumLimit = nodes + ENUM_NODES_PER_DEPTH;
    enumAbort = false;
    dfs1(tw0, fl0, sl0, d1, 6);
    if (p1List.length === 0) continue;
    const cands = [];
    for (const moves of p1List) {
      const s = phase2StateOf(st0, moves);
      cands.push({ moves, cp: s.cp, ep: s.ep, sp: s.sp, lb: p2Heuristic(s.cp, s.ep, s.sp) });
    }
    cands.sort((a, b) => a.lb - b.lb);
    for (const cand of cands) {
      if (aborted) break;
      const limit = Math.min(bestLen - d1 - 1, 18);
      if (limit < cand.lb) continue;
      const sol2 = solvePhase2(cand.cp, cand.ep, cand.sp, limit);
      if (sol2) {
        const total = d1 + sol2.length;
        if (total < bestLen) { bestLen = total; best = cand.moves.concat(sol2); }
        if (bestLen <= 18) break;
      }
    }
  }

  if (best === null) {
    // Fallback: first phase-1 solution at depth 12, phase 2 up to 18
    // moves, with a fresh node budget.  Depth-12 phase-1 solutions always
    // exist, and phase 2 never needs more than 18 moves, so this succeeds.
    nodes = 0; aborted = false;
    p1List = []; p1Max = 1; p1Target = 12;
    enumLimit = nodes + ENUM_NODES_PER_DEPTH;
    enumAbort = false;
    dfs1(tw0, fl0, sl0, 12, 6);
    if (p1List.length === 0) throw new Error('phase-1 fallback failed');
    const s = phase2StateOf(st0, p1List[0]);
    const sol2 = solvePhase2(s.cp, s.ep, s.sp, 18);
    if (!sol2) throw new Error('phase-2 fallback failed');
    best = p1List[0].concat(sol2);
  }

  if (!verifySolved(st0, best)) throw new Error('internal error: solution does not solve the cube');
  return best;
}

// ---------------------------------------------------------------- driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
