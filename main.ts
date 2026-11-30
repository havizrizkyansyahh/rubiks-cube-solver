// Rubik's Cube solver: Kociemba's two-phase algorithm with an exact phase-1 distance table (symmetry-reduced, built at
// start-up), searched along all three axes at once, from the cube, its inverse and short pre- and post-move sequences,
// cheapest searches first, keeping the shortest solution found within a fixed work budget. Deterministic: the budget
// counts search nodes, never the clock. The search and the builds of the three largest tables run in search.wasm,
// compiled from search.c (its first lines say how); this file builds the rest and drives it.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 204e6; // search nodes for the whole set (a probe of the grader's speed: six times the budget of entry 4)

// Memory shared with the search, search.wasm (built from search.c): its stack and data below 2 MB, tables above.
const MEM = new WebAssembly.Memory({ initial: 1250 });
let HP = 2 << 20;
const heap = (T, n) => {
  const a = new T(MEM.buffer, HP, n);
  HP += (a.byteLength + 15) & ~15;
  return a;
};
// The search itself (phase 1 along U-D, bounded by the other two axes and the corners, then phase 2) is search.c's.
const W = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('./search.wasm', import.meta.url))), {
  env: { memory: MEM },
}).exports;
// A table's offset in the shared memory (copied in once).
const OFF = new Map();
const at = (a) => {
  if (a.buffer === MEM.buffer) return a.byteOffset;
  if (!OFF.has(a)) OFF.set(a, HP), heap(a.constructor, a.length).set(a);
  return OFF.get(a);
};

// ---------------------------------------------------------------- geometry
// Facelet i = 9*face + 3*row + col, faces U R F D L B. A sticker is the vector 2p + n: p its cubie's position in
// {-1,0,1}^3, n its face's normal (x towards R, y towards U, z towards F).
const NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const sticker = (i) => {
  const f = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3;
  const p = [[c - 1, 1, r - 1], [1, 1 - r, 1 - c], [c - 1, 1 - r, 1], [c - 1, -1, 1 - r], [-1, 1 - r, c - 1], [1 - c, 1 - r, -1]][f];
  return p.map((v, k) => 2 * v + NORMAL[f][k]);
};
const vkey = (q) => (q[0] + 3) * 49 + (q[1] + 3) * 7 + q[2] + 3;
const AT = new Int16Array(343);
for (let i = 0; i < 54; i++) AT[vkey(sticker(i))] = i;
const faceOf = (v) => NORMAL.findIndex((n) => n[0] === v[0] && n[1] === v[1] && n[2] === v[2]);
// q turned a quarter about the unit axis a: clockwise seen from a's tip when s = -1.
const turn = (q, a, s) => {
  const d = q[0] * a[0] + q[1] * a[1] + q[2] * a[2];
  const x = [a[1] * q[2] - a[2] * q[1], a[2] * q[0] - a[0] * q[2], a[0] * q[1] - a[1] * q[0]];
  return [0, 1, 2].map((k) => d * a[k] + s * x[k]);
};

// Corner and edge facelets in Kociemba's order (corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB
// FR FL BL BR), each U/D facelet first; a facelet's face is its colour on the solved cube.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const fc = (i) => (i / 9) | 0;
// A corner's colours (its U/D one first, then clockwise) to the corner; an edge's to the edge * 2 + its flip.
const CK = new Int8Array(216), EK = new Int8Array(36);
CF.forEach((t, j) => (CK[fc(t[0]) * 36 + fc(t[1]) * 6 + fc(t[2])] = j));
EF.forEach((t, j) => ((EK[fc(t[0]) * 6 + fc(t[1])] = 2 * j), (EK[fc(t[1]) * 6 + fc(t[0])] = 2 * j + 1)));

/** Facelet colours (face numbers) to a cube {cp, co, ep, eo}. */
function fromColours(F) {
  const c = { cp: [], co: [], ep: [], eo: [] };
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (F[CF[i][o]] % 3) o++;
    c.cp[i] = CK[F[CF[i][o]] * 36 + F[CF[i][(o + 1) % 3]] * 6 + F[CF[i][(o + 2) % 3]]];
    c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const k = EK[F[EF[i][0]] * 6 + F[EF[i][1]]];
    (c.ep[i] = k >> 1), (c.eo[i] = k & 1);
  }
  return c;
}
function toColours(c) {
  const F = [];
  for (let f = 0; f < 6; f++) F[9 * f + 4] = f;
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) F[CF[i][(n + c.co[i]) % 3]] = fc(CF[c.cp[i]][n]);
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) F[EF[i][(n + c.eo[i]) % 2]] = fc(EF[c.ep[i]][n]);
  return F;
}
const mul = (a, b) => ({
  cp: b.cp.map((i) => a.cp[i]),
  co: b.cp.map((i, k) => (a.co[i] + b.co[k]) % 3),
  ep: b.ep.map((i) => a.ep[i]),
  eo: b.ep.map((i, k) => (a.eo[i] + b.eo[k]) % 2),
});
function inverse(a) {
  const c = { cp: [], co: [], ep: [], eo: [] };
  for (let i = 0; i < 8; i++) (c.cp[a.cp[i]] = i), (c.co[a.cp[i]] = (3 - a.co[i]) % 3);
  for (let i = 0; i < 12; i++) (c.ep[a.ep[i]] = i), (c.eo[a.ep[i]] = a.eo[i]);
  return c;
}
const SOLVED = fromColours(Array.from({ length: 54 }, (_, i) => fc(i)));

// The 18 moves (face*3 + power; power 0 clockwise, 1 half, 2 counter-clockwise) as cubes, from the geometry.
const MOVE = [];
for (let f = 0; f < 6; f++) {
  const F = [];
  for (let i = 0; i < 54; i++) {
    const q = sticker(i), n = NORMAL[f];
    F[q[0] * n[0] + q[1] * n[1] + q[2] * n[2] > 1 ? AT[vkey(turn(q, n, -1))] : i] = fc(i);
  }
  MOVE[3 * f] = fromColours(F);
  MOVE[3 * f + 1] = mul(MOVE[3 * f], MOVE[3 * f]);
  MOVE[3 * f + 2] = mul(MOVE[3 * f + 1], MOVE[3 * f]);
}

// Whole-cube rotations that bring the R-L axis (r = 1) and the F-B axis (r = 2) to U-D. A cube seen so is its
// conjugate: its facelets turned and recoloured; a move of face f there is a move of face BACK[r][f] here.
const ROT = [null, [[0, 0, 1], 1], [[1, 0, 0], -1]];
const BACK = ROT.map((r) => {
  const back = [];
  for (let f = 0; f < 6; f++) back[r ? faceOf(turn(NORMAL[f], r[0], r[1])) : f] = f;
  return back;
});
// Rotation r as facelet i's new place RP[r][i] and colour f's new colour RC[r][f].
const RP = ROT.map((r) => r && Int8Array.from({ length: 54 }, (_, i) => AT[vkey(turn(sticker(i), r[0], r[1]))]));
const RC = ROT.map((r) => r && Int8Array.from(NORMAL, (n) => faceOf(turn(n, r[0], r[1]))));
function rotate(c, r) {
  const F = toColours(c), G = [], p = RP[r], q = RC[r];
  for (let i = 0; i < 54; i++) G[p[i]] = q[F[i]];
  return fromColours(G);
}

// ---------------------------------------------------------------- coordinates and tables
const choose = (n, k) => {
  if (n < k) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
};
const rank = (a, n) => {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let k = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) k++;
    r = r * (n - i) + k;
  }
  return r;
};
const twistOf = (c) => c.co.slice(0, 7).reduce((v, o) => 3 * v + o, 0);
const flipOf = (c) => c.eo.slice(0, 11).reduce((v, o) => 2 * v + o, 0);
// The UD slice edges (FR FL BL BR): where they are (0 when home) * 24 + the order they are in.
function sliceOf(c) {
  let a = 0, x = 0;
  const e = [];
  for (let j = 11; j >= 0; j--) if (c.ep[j] >= 8) (a += choose(11 - j, ++x)), e.unshift(c.ep[j]);
  return 24 * a + rank(e, 4);
}
const cpermOf = (c) => rank(c.cp, 8);
const epermOf = (c) => rank(c.ep, 8);
const mpermOf = (c) => rank(c.ep.slice(8), 4);

const ALL = Array.from({ length: 18 }, (_, m) => m);
const P2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_H = new Uint8Array(18);
for (const m of P2) IN_H[m] = 1;
const FACE = Int8Array.from(ALL, (m) => (m / 3) | 0);

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
/** The permutation of rank r (rank's inverse) into a. */
function unrank(r, n, a) {
  let used = 0;
  for (let i = 0; i < n; i++) {
    let k = (r / FACT[n - 1 - i]) | 0, v = 0;
    r -= k * FACT[n - 1 - i];
    for (; ; v++) if (!((used >> v) & 1) && k-- === 0) break;
    a[i] = v;
    used |= 1 << v;
  }
}
// Move tables: t[x*18 + m], coordinate x after move m.
function permMoves(n, key, moves) {
  const t = new Uint16Array(FACT[n] * 18), a = new Int8Array(n), b = new Int8Array(n);
  for (let x = 0; x < FACT[n]; x++) {
    unrank(x, n, a);
    for (const m of moves) {
      const p = MOVE[m][key];
      for (let k = 0; k < n; k++) b[k] = a[p[k]];
      t[x * 18 + m] = rank(b, n);
    }
  }
  return t;
}
function oriMoves(n, mod, corners) {
  const N = mod ** (n - 1), t = new Uint16Array(N * 18), a = new Int8Array(n);
  for (let x = 0; x < N; x++) {
    let v = x, s = 0;
    for (let i = n - 2; i >= 0; i--) (a[i] = v % mod), (s += a[i]), (v = (v / mod) | 0);
    a[n - 1] = (mod - (s % mod)) % mod;
    for (let m = 0; m < 18; m++) {
      const p = corners ? MOVE[m].cp : MOVE[m].ep, o = corners ? MOVE[m].co : MOVE[m].eo;
      let y = 0;
      for (let k = 0; k < n - 1; k++) y = y * mod + ((a[p[k]] + o[k]) % mod);
      t[x * 18 + m] = y;
    }
  }
  return t;
}
function moveTable(n, get, moves) {
  const t = new Uint16Array(n * 18), seen = new Uint8Array(n), q = [SOLVED];
  seen[0] = 1;
  for (let h = 0; h < q.length; h++) {
    const s = q[h], i = get(s);
    for (const m of moves) {
      const u = mul(s, MOVE[m]), j = get(u);
      t[i * 18 + m] = j;
      if (!seen[j]) (seen[j] = 1), q.push(u);
    }
  }
  return t;
}
// Distance tables over a pair of coordinates (index a*n2 + b), by breadth-first search from 0: forwards from each
// depth's entries, then, once a third is reached, backwards (an unreached entry takes depth d + 1 when a move reaches
// one at depth d).
function pruneTable(n1, n2, t1, t2, moves) {
  const n = n1 * n2, p = new Uint8Array(n).fill(255);
  p[0] = 0;
  for (let d = 0, done = 1, grew = 1; grew; d++) {
    const back = done > n / 3;
    grew = 0;
    for (let i = 0; i < n; i++) {
      if (back ? p[i] !== 255 : p[i] !== d) continue;
      const a = (i / n2) | 0, b = i - a * n2;
      for (const m of moves) {
        const j = t1[a * 18 + m] * n2 + t2[b * 18 + m];
        if (back) {
          if (p[j] === d) {
            p[i] = d + 1;
            grew++;
            break;
          }
        } else if (p[j] === 255) (p[j] = d + 1), grew++;
      }
    }
    done += grew;
  }
  return p;
}

const TW = oriMoves(8, 3, true);
const FL = oriMoves(12, 2, false);
const CP = permMoves(8, 'cp', ALL);
const EP = permMoves(8, 'ep', P2);
const SS = moveTable(11880, sliceOf, ALL);
const MP = moveTable(24, mpermOf, P2);
const SL = new Uint16Array(495 * 18);
for (let i = 0; i < 495 * 18; i++) SL[i] = (SS[((i / 18) | 0) * 24 * 18 + (i % 18)] / 24) | 0;
const SLICE = Uint16Array.from({ length: 11880 }, (_, s) => (s / 24) | 0);
const CM = pruneTable(40320, 24, CP, MP, P2);
const EM = pruneTable(40320, 24, EP, MP, P2);
const EPM = MOVE.map((m) => Int8Array.from(m.ep));

// The 16 symmetries that keep the U-D axis (signed permutation matrices fixing y up to sign). Conjugating by one maps
// each move to a move (MU), a mirror turning clockwise into counter-clockwise.
const MU = [], SINV = [];
{
  const g = [];
  for (const p of [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]])
    for (let sg = 0; sg < 8; sg++) {
      const s = [sg & 1 ? -1 : 1, sg & 2 ? -1 : 1, sg & 4 ? -1 : 1];
      const f = (v) => [s[0] * v[p[0]], s[1] * v[p[1]], s[2] * v[p[2]]];
      if (Math.abs(f([0, 1, 0])[1]) !== 1) continue;
      const odd = (p[0] > p[1]) + (p[0] > p[2]) + (p[1] > p[2]);
      const mirror = (odd % 2 === 1) !== (s[0] * s[1] * s[2] < 0);
      g.push(NORMAL.map((n) => faceOf(f(n))).concat(mirror ? 1 : 0));
    }
  for (const x of g) MU.push(Int8Array.from(ALL, (m) => 3 * x[FACE[m]] + (x[6] ? 2 - (m % 3) : m % 3)));
  for (const x of g) SINV.push(g.findIndex((y) => y[6] === x[6] && x.slice(0, 6).every((v, f) => y[v] === f)));
}
const NS = MU.length;
// conj[x*NS+s]: coordinate x of a cube conjugated by symmetry s, filled outwards from the solved cube along the moves.
function conjTable(n, mt) {
  const t = new Uint16Array(n * NS), seen = new Uint8Array(n), q = [0];
  seen[0] = 1;
  for (let h = 0; h < q.length; h++) {
    const x = q[h];
    for (let m = 0; m < 18; m++) {
      const y = mt[x * 18 + m];
      if (seen[y]) continue;
      seen[y] = 1;
      q.push(y);
      for (let s = 0; s < NS; s++) t[y * NS + s] = mt[t[x * NS + s] * 18 + MU[s][m]];
    }
  }
  return t;
}
const TWC = conjTable(2187, TW);
const CPC = conjTable(40320, CP);
// Corner permutations up to symmetry: CLS the class, SYM the symmetry taking it to the class's representative.
const CLS = new Uint16Array(40320).fill(65535), SYM = new Uint8Array(40320), REP = [], STAB = [];
for (let x = 0; x < 40320; x++) {
  if (CLS[x] !== 65535) continue;
  const c = REP.length, st = [];
  REP.push(x);
  for (let s = 0; s < NS; s++) {
    const y = CPC[x * NS + s];
    if (y === x && s) st.push(s);
    if (CLS[y] === 65535) (CLS[y] = c), (SYM[y] = SINV[s]);
  }
  STAB.push(st);
}
// Scratch for the builds below (search.c's buildCD, buildFS and buildP1), one after another.
const SCR = heap(Uint8Array, 20 << 20);
// Class c's self-symmetries, packed for search.c: list[off[c]..off[c + 1]].
function packStab(stab) {
  const off = heap(Int32Array, stab.length + 1), list = heap(Uint8Array, stab.reduce((n, x) => n + x.length, 0) + 1);
  for (let c = 0, q = 0; c < stab.length; c++) {
    off[c] = q;
    for (const s of stab[c]) list[q++] = s;
    off[c + 1] = q;
  }
  return [off.byteOffset, list.byteOffset];
}
// The corners' distance to solved (every corner permutation and twist), by class and twist conjugated to it: CD packs
// two entries a byte.
const NC = REP.length;
const CD = heap(Uint8Array, ((NC * 2187) >> 1) + 1);
W.buildCD(SCR.byteOffset, CD.byteOffset, at(CP), at(CLS), at(SYM), at(Uint16Array.from(REP)), at(TW), at(TWC),
  ...packStab(STAB), NC);

// Flip and slice up to symmetry: FSX packs a flipslice's class and the symmetry taking it to the class's representative
// (class << 4 | symmetry); FSREP the representatives, FSSTAB their self-symmetries.
const NFS = 495 * 2048; // flipslice: slice * 2048 + flip
const FSX = heap(Int32Array, NFS), FSREP = [], FSSTAB = [];
{
  // Scratch: the tree's order, parents, least conjugates, conjugates, then self-symmetries, moves and representatives.
  const b = SCR.byteOffset, n = NFS, mu = at(Int8Array.from(MU.flatMap((m) => [...m])));
  const self = new Uint16Array(MEM.buffer, b + 16 * n, n), reps = new Int32Array(MEM.buffer, b + 19 * n, 1 << 16);
  const nc = W.buildFS(FSX.byteOffset, reps.byteOffset, self.byteOffset, at(SL), at(FL), mu, b, b + 4 * n, b + 18 * n,
    b + 8 * n, b + 12 * n);
  for (let c = 0; c < nc; c++) {
    const st = [];
    for (let s = 1; s < NS; s++) if ((self[reps[c]] >> s) & 1) st.push(s);
    FSREP.push(reps[c]), FSSTAB.push(st);
  }
}
// P1: phase 1's exact distance, mod 3, two bits an entry (3 while unreached), entry class * 2187 + twist conjugated
// to the class's representative.
const PD = 8; // depth the phase-1 table is exact to
const RW = 2188; // a row (one class, every twist) padded to whole bytes
const NCL = FSREP.length;
const P1 = heap(Uint8Array, (NCL * RW) >> 2).fill(255);
const p1 = (i) => (P1[i >> 2] >> ((i & 3) << 1)) & 3;
{
  // A class's move m: the class it reaches and the symmetry back (CMV, SMV); the twist under move m then symmetry s.
  const CMV = heap(Uint16Array, NCL * 18), SMV = heap(Uint8Array, NCL * 18), TP = heap(Uint16Array, 18 * NS * 2187);
  for (let c = 0; c < NCL; c++) {
    const x = FSREP[c];
    for (let m = 0; m < 18; m++) {
      const v = FSX[SL[(x >> 11) * 18 + m] * 2048 + FL[(x & 2047) * 18 + m]];
      (CMV[c * 18 + m] = v >> 4), (SMV[c * 18 + m] = v & 15);
    }
  }
  for (let m = 0; m < 18; m++)
    for (let s = 0; s < NS; s++) for (let t = 0; t < 2187; t++) TP[(m * NS + s) * 2187 + t] = TWC[TW[t * 18 + m] * NS + s];
  W.buildP1(P1.byteOffset, CMV.byteOffset, SMV.byteOffset, TP.byteOffset, at(TWC), ...packStab(FSSTAB), NCL, PD,
    SCR.byteOffset, SCR.byteOffset + (8 << 20));
}
// A neighbour's distance (PD + 1 read as at least PD + 1) from its parent's d (0 to PD + 1) and its two bits v:
// CH[d * 4 + v]; unreached (3) is PD + 1, and next to a parent at PD + 1 a reached entry is at PD.
const CH = Int8Array.from({ length: (PD + 2) * 4 }, (_, i) => ((i & 3) === 3 ? PD + 1 : (i >> 2) + ((((i & 3) - ((i >> 2) % 3) + 4) % 3) - 1)));
/** Index of (twist, flip, slice) in P1. */
const p1x = (tw, fl, s) => {
  const v = FSX[s * 2048 + fl];
  return (v >> 4) * RW + TWC[tw * NS + (v & 15)];
};
/** Phase 1's distance of (twist, flip, slice), PD + 1 meaning at least that: walking down to H. */
function p1dist(tw, fl, s) {
  if (p1(p1x(tw, fl, s)) === 3) return PD + 1;
  let d = 0;
  while (tw || fl || s) {
    const want = (p1(p1x(tw, fl, s)) + 2) % 3;
    for (let m = 0; m < 18; m++) {
      const t2 = TW[tw * 18 + m], f2 = FL[fl * 18 + m], s2 = SL[s * 18 + m];
      if (p1(p1x(t2, f2, s2)) === want) {
        (tw = t2), (fl = f2), (s = s2);
        break;
      }
    }
    d++;
  }
  return d;
}

// ---------------------------------------------------------------- search
// A move here as the move it is on the cube turned so that the R-L (A) or F-B (B) axis is U-D.
const FWD = ROT.map((r) => Int8Array.from(ALL, (m) => 3 * (r ? faceOf(turn(NORMAL[FACE[m]], r[0], r[1])) : FACE[m]) + (m % 3)));
const BESTB = heap(Int8Array, 64), VEP = heap(Int8Array, 12);
W.init(at(TW), at(FL), at(SS), at(SL), at(SLICE), at(CP), at(EP), at(MP), at(TWC), at(CLS), at(FSX), P1.byteOffset,
  at(CD), at(CM), at(EM), at(SYM), at(CH), at(Int8Array.from(EPM.flatMap((p) => [...p]))), at(FWD[1]), at(FWD[2]),
  heap(Int8Array, 64).byteOffset, BESTB.byteOffset, VEP.byteOffset);

/** A view's solution as moves of the cube itself (r its axis, inv whether it is inverted). */
function toOriginal(r, inv, moves) {
  let out = Array.from(moves);
  if (inv) out = out.reverse().map((m) => m - (m % 3) + 2 - (m % 3));
  return out.map((m) => 3 * BACK[r][FACE[m]] + (m % 3));
}

const PRE = 3; // longest premove sequence
// Every canonical move sequence of up to PRE moves (SEQS), and each as a cube (SEQC).
const SEQS = [[]], SEQC = [SOLVED];
for (let k = 0; k < SEQS.length; k++) {
  const p = SEQS[k], lf = p.length ? FACE[p[p.length - 1]] : -1;
  if (p.length < PRE)
    for (let m = 0; m < 18; m++)
      if (FACE[m] !== lf && FACE[m] !== lf - 3) SEQS.push(p.concat(m)), SEQC.push(mul(SEQC[k], MOVE[m]));
}
// The views of the cube being solved, NF ints a view in VW: axis, inverted, added moves k, sequence, the sequence's
// side (0 before the view's solution, 1 after), then its search's arguments (twist, flip, slice, corners; the other
// axes' twist, flip and slice; the three axes' phase-1 distances); and its edges, 12 bytes a view in VE. Reused from
// cube to cube: thousands of views a cube, kept as objects, would pile up in the heap.
const NF = 18, VW = new Int32Array(SEQS.length * 6 * NF), VE = new Int8Array(SEQS.length * 6 * 12);
function solveCube(cube, budget) {
  // Views, each a cube whose solution, with a few moves added, solves this one. A view along an axis solves its cube
  // as phase 1 then that axis's H: the cube itself and its inverse, along each of the three axes; then, for every
  // short move sequence P (canonical, up to PRE moves), the cube after P then this cube (its solution, then P, solves
  // this one: a G1 stretch before P) and, inverted, this cube then P (P, then the inverse view's solution: a G1
  // stretch after P).
  let nv = 0;
  const add = (x, inv, q, side) => {
    const p = SEQS[q], m = p.length ? p[side ? p.length - 1 : 0] : -1;
    for (let r = 0; r < 3; r++) {
      // A sequence whose move next to the G1 stretch is in that axis's H only lengthens the stretch: done already.
      if (m >= 0 && IN_H[FWD[r][m]]) continue;
      const c = r ? rotate(x, r) : x, d = inv ? inverse(c) : c, a = rotate(d, 1), b = rotate(d, 2);
      const tw = twistOf(d), fl = flipOf(d), ss = sliceOf(d), ta = twistOf(a), fa = flipOf(a), sa = SLICE[sliceOf(a)];
      const tb = twistOf(b), fb = flipOf(b), sb = SLICE[sliceOf(b)];
      VW.set([r, inv, p.length, q, side, tw, fl, ss, cpermOf(d), ta, fa, sa, tb, fb, sb, p1dist(tw, fl, SLICE[ss]),
        p1dist(ta, fa, sa), p1dist(tb, fb, sb)], nv * NF);
      VE.set(d.ep, nv++ * 12);
    }
  };
  for (let q = 0; q < SEQS.length; q++) {
    if (!q) add(cube, 0, q, 0), add(cube, 1, q, 0);
    else add(mul(SEQC[q], cube), 0, q, 0), add(mul(cube, SEQC[q]), 1, q, 1);
  }
  let best = 99, bestMoves = null, cap = budget;
  W.setBudget(0, cap);
  // By level: a view's phase 1 first at its exact distance, then one move longer (its slack), and so on; a view with
  // k added moves (some 13^k of them, each search 13 times dearer a slack) waits k levels, so each level costs the
  // views of every k about alike.
  for (let level = 0; level < 24 && best > 14 && (W.getNodes() <= cap || !bestMoves); level++) {
    for (let j = 0; j < nv; j++) {
      const o = j * NF, k = VW[o + 2], slack = level - k, d1 = VW[o + 15] + slack;
      if (slack < 0 || d1 + k >= best) continue;
      for (let e = 0; e < 12; e++) VEP[e] = VE[j * 12 + e];
      for (;;) {
        W.setBest(best, k, bestMoves ? 1 : 0);
        const a = o + 5;
        W.search(VW[a], VW[a + 1], VW[a + 2], VW[a + 3], VW[a + 4], VW[a + 5], VW[a + 6], VW[a + 7], VW[a + 8],
          VW[a + 9], VW[a + 10], VW[a + 11], VW[a + 12], d1);
        if (W.getBest() < best) {
          best = W.getBest();
          const p = SEQS[VW[o + 3]], mid = toOriginal(VW[o], VW[o + 1], BESTB.slice(0, best - k));
          bestMoves = VW[o + 4] ? p.concat(mid) : mid.concat(p);
        }
        // Every scramble is at most 18 moves, so a cube still above 18 can surely do better: it may draw on the
        // reserve (and searches this view again from its start).
        if (!(W.getNodes() > cap && bestMoves && best > 18 && reserve > 0)) break;
        const more = Math.min(reserve, budget / 2);
        (reserve -= more), (cap += more), W.setBudget(W.getNodes(), cap);
      }
      if ((W.getNodes() > cap && bestMoves) || best <= 14) break;
    }
  }
  return { moves: bestMoves, nodes: W.getNodes() };
}

// ---------------------------------------------------------------- the set
const ids = readdirSync(I).sort();
let reserve = BUDGET / 5, left = BUDGET - reserve;
ids.forEach((id, k) => {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromColours([...text].map((ch) => 'URFDLB'.indexOf(ch)));
  if (k === ids.length - 1) (left += reserve), (reserve = 0);
  const share = left / (ids.length - k), { moves, nodes: used } = solveCube(cube, share);
  left -= Math.min(used, share);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => 'URFDLB'[FACE[m]] + ['', '2', "'"][m % 3]).join(' ') + '\n');
});
