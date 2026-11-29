// Rubik's Cube solver: Kociemba's two-phase algorithm with an exact phase-1 distance table (symmetry-reduced, built at
// start-up), searched along all three axes at once, from the cube, its inverse and short pre- and post-move sequences,
// cheapest searches first, keeping the shortest solution found within a fixed work budget. Deterministic: the budget
// counts search nodes, never the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 27e6; // search nodes for the whole set (graders run some 5 times slower than a fast laptop)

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

/** Facelet colours (face numbers) to a cube {cp, co, ep, eo}. */
function fromColours(F) {
  const c = { cp: [], co: [], ep: [], eo: [] };
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (F[CF[i][o]] % 3) o++;
    const a = F[CF[i][o]], b = F[CF[i][(o + 1) % 3]], d = F[CF[i][(o + 2) % 3]];
    c.cp[i] = CF.findIndex((t) => fc(t[0]) === a && fc(t[1]) === b && fc(t[2]) === d);
    c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = F[EF[i][0]], b = F[EF[i][1]];
    let j = EF.findIndex((t) => fc(t[0]) === a && fc(t[1]) === b), o = 0;
    if (j < 0) (j = EF.findIndex((t) => fc(t[0]) === b && fc(t[1]) === a)), (o = 1);
    c.ep[i] = j;
    c.eo[i] = o;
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
function rotate(c, r) {
  const [a, s] = ROT[r], F = toColours(c), G = [];
  for (let i = 0; i < 54; i++) G[AT[vkey(turn(sticker(i), a, s))]] = faceOf(turn(NORMAL[F[i]], a, s));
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
// The corners' distance to solved (every corner permutation and twist), by class and twist conjugated to it: CD packs
// two entries a byte.
const NC = REP.length;
const CD = new Uint8Array(((NC * 2187) >> 1) + 1);
{
  const cd = new Uint8Array(NC * 2187).fill(255);
  // Sets an entry and those its class's symmetries make equal to it; counts the ones new.
  const set = (c, t, d) => {
    let k = 0;
    if (cd[c * 2187 + t] === 255) (cd[c * 2187 + t] = d), k++;
    for (const s of STAB[c]) {
      const j = c * 2187 + TWC[t * NS + s];
      if (cd[j] === 255) (cd[j] = d), k++;
    }
    return k;
  };
  set(0, 0, 0);
  for (let d = 0, done = 1, grew = 1; grew; d++) {
    const back = done > (NC * 2187) / 4;
    grew = 0;
    for (let i = 0; i < NC * 2187; i++) {
      if (back ? cd[i] !== 255 : cd[i] !== d) continue;
      const c = (i / 2187) | 0, t = i - c * 2187, r = REP[c];
      for (let m = 0; m < 18; m++) {
        const cp = CP[r * 18 + m], j = CLS[cp] * 2187 + TWC[TW[t * 18 + m] * NS + SYM[cp]];
        if (back) {
          if (cd[j] === d) {
            grew += set(c, t, d + 1);
            break;
          }
        } else if (cd[j] === 255) {
          const c2 = (j / 2187) | 0;
          grew += set(c2, j - c2 * 2187, d + 1);
        }
      }
    }
    done += grew;
  }
  for (let i = 0; i < NC * 2187; i++) CD[i >> 1] |= cd[i] << ((i & 1) << 2);
}

// Flip and slice up to symmetry: FSC the class, FSS the symmetry taking it to the class's representative.
const NFS = 495 * 2048; // flipslice: slice * 2048 + flip
const FSC = new Uint16Array(NFS), FSS = new Uint8Array(NFS), FSREP = [], FSSTAB = [];
{
  // A breadth-first tree over flipslice gives each symmetry's conjugate in one pass; the least conjugate represents.
  const ord = new Int32Array(NFS), par = new Int32Array(NFS), pm = new Uint8Array(NFS), seen = new Uint8Array(NFS);
  let qt = 1;
  seen[0] = 1;
  for (let qh = 0; qh < qt; qh++) {
    const x = ord[qh], sl = x >> 11, fl = x & 2047;
    for (let m = 0; m < 18; m++) {
      const y = SL[sl * 18 + m] * 2048 + FL[fl * 18 + m];
      if (!seen[y]) (seen[y] = 1), (ord[qt++] = y), (par[y] = x), (pm[y] = m);
    }
  }
  const least = Int32Array.from({ length: NFS }, (_, x) => x), cs = new Int32Array(NFS), self = new Map([[0, []]]);
  for (let s = 1; s < NS; s++) {
    self.get(0).push(s);
    for (let k = 1; k < NFS; k++) {
      const y = ord[k], cx = cs[par[y]], mm = MU[s][pm[y]];
      const v = (cs[y] = SL[(cx >> 11) * 18 + mm] * 2048 + FL[(cx & 2047) * 18 + mm]);
      if (v < least[y]) (least[y] = v), (FSS[y] = s);
      if (v === y) self.has(y) ? self.get(y).push(s) : self.set(y, [s]);
    }
  }
  for (let x = 0; x < NFS; x++) {
    if (least[x] === x) (FSC[x] = FSREP.length), FSREP.push(x), FSSTAB.push(self.get(x) ?? []);
    else FSC[x] = FSC[least[x]];
  }
}
// P1: phase 1's exact distance, mod 3, two bits an entry (3 while unreached), entry class * 2187 + twist conjugated
// to the class's representative. FSX packs a flipslice's class and symmetry (class << 4 | symmetry).
const FSX = Int32Array.from(FSC, (c, i) => (c << 4) | FSS[i]);
const PD = 8; // depth the phase-1 table is exact to
const RW = 2188; // a row (one class, every twist) padded to whole bytes
const NCL = FSREP.length;
const P1 = new Uint8Array((NCL * RW) >> 2).fill(255);
const p1 = (i) => (P1[i >> 2] >> ((i & 3) << 1)) & 3;
{
  const put = (i, v) => (P1[i >> 2] ^= (3 ^ v) << ((i & 3) << 1));
  // A class's move m: the class it reaches and the symmetry back (CMV, SMV); the twist under move m then symmetry s.
  const CMV = new Uint16Array(NCL * 18), SMV = new Uint8Array(NCL * 18), TP = new Uint16Array(18 * NS * 2187);
  for (let c = 0; c < NCL; c++) {
    const x = FSREP[c];
    for (let m = 0; m < 18; m++) {
      const y = SL[(x >> 11) * 18 + m] * 2048 + FL[(x & 2047) * 18 + m];
      (CMV[c * 18 + m] = FSC[y]), (SMV[c * 18 + m] = FSS[y]);
    }
  }
  for (let m = 0; m < 18; m++)
    for (let s = 0; s < NS; s++) for (let t = 0; t < 2187; t++) TP[(m * NS + s) * 2187 + t] = TWC[TW[t * 18 + m] * NS + s];
  // Sets entry (c, t) and those its class's symmetries make equal to it, where unreached; lists them in out.
  const mark = (c, t, v, out) => {
    let k = 0, j = c * RW + t;
    if (p1(j) === 3) put(j, v), k++, out && out.push(j);
    for (const s of FSSTAB[c]) if (p1((j = c * RW + TWC[t * NS + s])) === 3) put(j, v), k++, out && out.push(j);
    return k;
  };
  // Out to depth PD only: an entry left unreached is at least PD + 1 away.
  const row = new Int16Array(2187);
  let front = [];
  mark(0, 0, 0, front);
  for (let d = 0; d < PD; d++) {
    const nv = (d + 1) % 3, next = d < 7 ? [] : null;
    if (d < 8) {
      // Forwards from the listed entries at depth d, while there are few.
      for (const i of front) {
        const c = (i / RW) | 0, t = i - c * RW;
        for (let m = 0; m < 18; m++) mark(CMV[c * 18 + m], TP[(m * NS + SMV[c * 18 + m]) * 2187 + t], nv, next);
      }
      front = next;
      continue;
    }
    // Forwards from depth 8, a row at a time: its entries at depth 8 (or 2 or 5, all of whose neighbours are reached).
    for (let c = 0; c < NCL; c++) {
      const b = c * RW;
      let n = 0;
      for (let t = 0; t < 2187; t++) if (p1(b + t) === 2) row[n++] = t;
      for (let m = 0; n && m < 18; m++) {
        const c2 = CMV[c * 18 + m], tp = (m * NS + SMV[c * 18 + m]) * 2187;
        for (let k = 0; k < n; k++) mark(c2, TP[tp + row[k]], nv, null);
      }
    }
  }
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
const MAX2 = 12; // longest phase 2 tried
const path = new Int8Array(64);
const e1 = new Int8Array(12), e2 = new Int8Array(12);
// The search is of the view's cube, which is the cube itself after the view's premoves (vk of them): a solution of
// it, then the premoves, solves the cube, so it is held to vk moves fewer than the best so far.
let nodes = 0, cap = 0, best = 0, bestMoves = null, view = null, vk = 0;

// A move here as the move it is on the cube turned so that the R-L (A) or F-B (B) axis is U-D.
const FWD = ROT.map((r) => Int8Array.from(ALL, (m) => 3 * (r ? faceOf(turn(NORMAL[FACE[m]], r[0], r[1])) : FACE[m]) + (m % 3)));
const MA = FWD[1], MB = FWD[2];

// Phase 1 to depth togo along the U-D axis (tw fl ss, its exact distance du), tracking the corners (cp) and the other
// two axes (ta fa sa, tb fb sb; da, db): their distances, like the corners', bound what is left of the whole solution.
// A node checks its children a bound at a time, each stage's table loads with no branch between them (so the memory
// system serves them together), keeping a list of the children still in bound; then it expands them. Scratch rows
// are per depth.
const SCR = () => new Int32Array(64 * 18);
const KM = SCR(), KX = SCR(), KT = SCR(), KF = SCR(), KS = SCR(), KD = SCR(), KL = SCR();
const KC = SCR(), KTA = SCR(), KFA = SCR(), KSA = SCR(), KDA = SCR(), KTB = SCR(), KFB = SCR(), KSB = SCR(), KDB = SCR();
function phase1(tw, fl, ss, cp, ta, fa, sa, tb, fb, sb, du, da, db, depth, togo, lf) {
  const t18 = tw * 18, f18 = fl * 18, s18 = ss * 18, c18 = cp * 18, rest = best - vk - depth - 1, o = depth * 18;
  const su = du * 4, sa3 = da * 4, sb3 = db * 4;
  let n = o;
  for (let m = 0; m < 18; m++) {
    const f = FACE[m];
    if (f === lf || f === lf - 3) {
      m += 2;
      continue;
    }
    const tw2 = TW[t18 + m], fl2 = FL[f18 + m], ss2 = SS[s18 + m];
    (KM[n] = m), (KT[n] = tw2), (KF[n] = fl2), (KS[n] = ss2);
    KX[n++] = p1x(tw2, fl2, SLICE[ss2]);
  }
  // U-D bound: the list KL[o..e) of children in it (branch-free).
  let e = o;
  for (let i = o; i < n; i++) {
    const d = CH[su + p1(KX[i])];
    (KD[i] = d), (KL[e] = i);
    e += d < togo ? 1 : 0;
  }
  // Axis A, then B, then the corners, each keeping in KL the children still in bound.
  for (let j = o; j < e; j++) {
    const i = KL[j], ma = MA[KM[i]], t = TW[ta * 18 + ma], f = FL[fa * 18 + ma], s = SL[sa * 18 + ma];
    (KTA[i] = t), (KFA[i] = f), (KSA[i] = s), (KX[i] = p1x(t, f, s));
  }
  let e2 = o;
  for (let j = o; j < e; j++) {
    const i = KL[j], d = CH[sa3 + p1(KX[i])];
    (KDA[i] = d), (KL[e2] = i);
    e2 += d < rest ? 1 : 0;
  }
  for (let j = o; j < e2; j++) {
    const i = KL[j], mb = MB[KM[i]], t = TW[tb * 18 + mb], f = FL[fb * 18 + mb], s = SL[sb * 18 + mb];
    (KTB[i] = t), (KFB[i] = f), (KSB[i] = s), (KX[i] = p1x(t, f, s));
  }
  e = o;
  for (let j = o; j < e2; j++) {
    const i = KL[j], d = CH[sb3 + p1(KX[i])];
    (KDB[i] = d), (KL[e] = i);
    e += d < rest ? 1 : 0;
  }
  for (let j = o; j < e; j++) {
    const i = KL[j], cp2 = CP[c18 + KM[i]];
    (KC[i] = cp2), (KX[i] = CLS[cp2] * 2187 + TWC[KT[i] * NS + SYM[cp2]]);
  }
  e2 = o;
  for (let j = o; j < e; j++) {
    const i = KL[j], k = KX[i];
    KL[e2] = i;
    e2 += ((CD[k >> 1] >> ((k & 1) << 2)) & 15) < rest ? 1 : 0;
  }
  for (let j = o; j < e2; j++) {
    const i = KL[j], m = KM[i];
    path[depth] = m;
    nodes++;
    if (togo > 1)
      phase1(KT[i], KF[i], KS[i], KC[i], KTA[i], KFA[i], KSA[i], KTB[i], KFB[i], KSB[i], KD[i], KDA[i], KDB[i], depth + 1, togo - 1, FACE[m]);
    else if (!IN_H[m]) endPhase1(KC[i], KS[i], depth + 1, FACE[m]);
    if (nodes > cap && bestMoves) return;
  }
}

function endPhase1(cp, mp, d1, lf) {
  const lim = Math.min(best - vk - 1 - d1, MAX2);
  if (CM[cp * 24 + mp] > lim) return;
  let a = e1, b = e2;
  a.set(view.ep);
  for (let i = 0; i < d1; i++) {
    const p = EPM[path[i]];
    for (let k = 0; k < 12; k++) b[k] = a[p[k]];
    const t = a;
    a = b;
    b = t;
  }
  const ep = rank(a, 8);
  const h = Math.max(CM[cp * 24 + mp], EM[ep * 24 + mp]);
  for (let d2 = h; d2 <= lim; d2++) {
    if (phase2(cp, ep, mp, d1, d2, lf)) {
      best = d1 + d2 + vk;
      bestMoves = view.post.concat(toOriginal(view, path.slice(0, d1 + d2)), view.pre);
      return;
    }
    if (nodes > cap && bestMoves) return;
  }
}

function phase2(cp, ep, mp, depth, togo, lf) {
  if (togo === 0) return true;
  for (let k = 0; k < 10; k++) {
    const m = P2[k], f = FACE[m];
    if (f === lf || f === lf - 3) continue;
    const cp2 = CP[cp * 18 + m], mp2 = MP[mp * 18 + m];
    if (CM[cp2 * 24 + mp2] >= togo) continue;
    const ep2 = EP[ep * 18 + m];
    if (EM[ep2 * 24 + mp2] >= togo) continue;
    nodes++;
    path[depth] = m;
    if (phase2(cp2, ep2, mp2, depth + 1, togo - 1, f)) return true;
  }
  return false;
}

/** A view's solution as moves of the cube itself. */
function toOriginal(v, moves) {
  let out = Array.from(moves);
  if (v.inv) out = out.reverse().map((m) => m - (m % 3) + 2 - (m % 3));
  return out.map((m) => 3 * BACK[v.r][FACE[m]] + (m % 3));
}

const PRE = 2; // longest premove sequence
function solveCube(cube, budget) {
  // Views, each a cube whose solution, with a few moves added, solves this one. A view along an axis solves its cube
  // as phase 1 then that axis's H: the cube itself and its inverse, along each of the three axes; then, for every
  // short move sequence P (canonical, up to PRE moves), the cube after P then this cube (its solution, then P, solves
  // this one: a G1 stretch before P) and, inverted, this cube then P (P, then the inverse view's solution: a G1
  // stretch after P).
  const views = [], seqs = [[]];
  for (let k = 0; k < seqs.length; k++) {
    const p = seqs[k], lf = p.length ? FACE[p[p.length - 1]] : -1;
    if (p.length < PRE) for (let m = 0; m < 18; m++) if (FACE[m] !== lf && FACE[m] !== lf - 3) seqs.push(p.concat(m));
  }
  const add = (x, inv, pre, post) => {
    for (let r = 0; r < 3; r++) {
      // A sequence whose move next to the G1 stretch is in that axis's H only lengthens the stretch: done already.
      if ((pre.length && IN_H[FWD[r][pre[0]]]) || (post.length && IN_H[FWD[r][post[post.length - 1]]])) continue;
      const c = r ? rotate(x, r) : x, d = inv ? inverse(c) : c, a = rotate(d, 1), b = rotate(d, 2);
      const tw = twistOf(d), fl = flipOf(d), ss = sliceOf(d);
      const ax = (y) => [twistOf(y), flipOf(y), SLICE[sliceOf(y)]];
      const [ta, fa, sa] = ax(a), [tb, fb, sb] = ax(b);
      views.push({
        r, inv, pre, post, k: pre.length + post.length, tw, fl, ss, cp: cpermOf(d), ep: Int8Array.from(d.ep),
        h: p1dist(tw, fl, SLICE[ss]), a: [ta, fa, sa], b: [tb, fb, sb], da: p1dist(ta, fa, sa), db: p1dist(tb, fb, sb),
      });
    }
  };
  for (const p of seqs) {
    let s = SOLVED;
    for (const m of p) s = mul(s, MOVE[m]);
    if (!p.length) add(cube, 0, p, p), add(cube, 1, p, p);
    else add(mul(s, cube), 0, p, []), add(mul(cube, s), 1, [], p);
  }
  nodes = 0;
  cap = budget;
  best = 99;
  bestMoves = null;
  // By level: a view's phase 1 first at its exact distance, then one move longer (its slack), and so on; a view with
  // k added moves (some 13^k of them, each search 13 times dearer a slack) waits k levels, so each level costs the
  // views of every k about alike.
  for (let level = 0; level < 24 && best > 14 && (nodes <= cap || !bestMoves); level++) {
    for (const v of views) {
      const slack = level - v.k, d1 = v.h + slack;
      if (slack < 0 || d1 + v.k >= best) continue;
      (view = v), (vk = v.k);
      for (;;) {
        if (d1 === 0) endPhase1(v.cp, v.ss, 0, -1);
        else phase1(v.tw, v.fl, v.ss, v.cp, ...v.a, ...v.b, v.h, v.da, v.db, 0, d1, -1);
        // Every scramble is at most 18 moves, so a cube still above 18 can surely do better: it may draw on the
        // reserve (and searches this view again from its start).
        if (!(nodes > cap && bestMoves && best > 18 && reserve > 0)) break;
        const more = Math.min(reserve, budget / 2);
        (reserve -= more), (cap += more);
      }
      if ((nodes > cap && bestMoves) || best <= 14) break;
    }
  }
  return { moves: bestMoves, nodes };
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
