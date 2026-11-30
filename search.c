// The solver's search, compiled to WebAssembly (search.wasm): phase 1 along the U-D axis with the other two axes and
// the corners bounding the whole solution, then phase 2 in H; and the builds of phase 1's distance table, the corners'
// distance table and the flip-slice symmetry classes. Tables live in the memory main.ts shares with it; init() is given
// their offsets. Built with clang (wasm32) and LLVM's wasm-ld:
//   clang --target=wasm32 -O3 -nostdlib -Wl,--no-entry -Wl,--import-memory -Wl,-z,stack-size=1048576
//     -Wl,--export=init -Wl,--export=setBest -Wl,--export=setBudget -Wl,--export=getBest -Wl,--export=getHave
//     -Wl,--export=getNodes -Wl,--export=search -Wl,--export=buildP1 -Wl,--export=buildCD -Wl,--export=buildFS
//     -o search.wasm search.c
typedef unsigned short u16;
typedef unsigned char u8;
typedef signed char i8;

static const u16 *TW, *FL, *SS, *SL, *SLICE, *CP, *EP, *MP, *TWC, *CLS;
static const int *FSX;
static const u8 *P1, *CD, *CM, *EM, *SYM;
static const i8 *CH, *EPM;
static i8 *PATH, *BEST_PATH, *VIEW_EP;

static const i8 FACE[18] = {0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5};
static const i8 P2[10] = {0, 1, 2, 4, 7, 9, 10, 11, 13, 16};
static const u8 IN_H[18] = {1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0};
static i8 MA[18], MB[18];

enum { RW = 2188, NS = 16, MAX2 = 12 };
static double nodes, cap;
static int best, vk, have;

void init(const u16 *tw, const u16 *fl, const u16 *ss, const u16 *sl, const u16 *slice, const u16 *cp, const u16 *ep,
          const u16 *mp, const u16 *twc, const u16 *cls, const int *fsx, const u8 *p1, const u8 *cd, const u8 *cm,
          const u8 *em, const u8 *sym, const i8 *ch, const i8 *epm, const i8 *ma, const i8 *mb, i8 *path, i8 *bestPath,
          i8 *viewEp) {
  TW = tw, FL = fl, SS = ss, SL = sl, SLICE = slice, CP = cp, EP = ep, MP = mp, TWC = twc, CLS = cls, FSX = fsx;
  P1 = p1, CD = cd, CM = cm, EM = em, SYM = sym, CH = ch, EPM = epm, PATH = path, BEST_PATH = bestPath, VIEW_EP = viewEp;
  for (int m = 0; m < 18; m++) MA[m] = ma[m], MB[m] = mb[m];
}
void setBest(int b, int k, int h) { best = b, vk = k, have = h; }
void setBudget(double used, double c) { nodes = used, cap = c; }
int getBest(void) { return best; }
int getHave(void) { return have; }
double getNodes(void) { return nodes; }

static inline int p1(int i) { return (P1[i >> 2] >> ((i & 3) << 1)) & 3; }
static inline int p1x(int tw, int fl, int s) {
  int v = FSX[s * 2048 + fl];
  return (v >> 4) * RW + TWC[tw * NS + (v & 15)];
}
static inline int rank8(const i8 *a) {
  int r = 0;
  for (int i = 0; i < 8; i++) {
    int k = 0;
    for (int j = i + 1; j < 8; j++) k += a[j] < a[i];
    r = r * (8 - i) + k;
  }
  return r;
}

static int phase2(int cp, int ep, int mp, int depth, int togo, int lf) {
  if (togo == 0) return 1;
  for (int k = 0; k < 10; k++) {
    int m = P2[k], f = FACE[m];
    if (f == lf || f == lf - 3) continue;
    int cp2 = CP[cp * 18 + m], mp2 = MP[mp * 18 + m];
    if (CM[cp2 * 24 + mp2] >= togo) continue;
    int ep2 = EP[ep * 18 + m];
    if (EM[ep2 * 24 + mp2] >= togo) continue;
    nodes++;
    PATH[depth] = m;
    if (phase2(cp2, ep2, mp2, depth + 1, togo - 1, f)) return 1;
  }
  return 0;
}

static void endPhase1(int cp, int mp, int d1, int lf) {
  int lim = best - vk - 1 - d1;
  if (lim > MAX2) lim = MAX2;
  if (CM[cp * 24 + mp] > lim) return;
  i8 e1[12], e2[12], *a = e1, *b = e2;
  for (int k = 0; k < 12; k++) a[k] = VIEW_EP[k];
  for (int i = 0; i < d1; i++) {
    const i8 *p = EPM + PATH[i] * 12;
    for (int k = 0; k < 12; k++) b[k] = a[p[k]];
    i8 *t = a;
    a = b, b = t;
  }
  int ep = rank8(a), h = CM[cp * 24 + mp], h2 = EM[ep * 24 + mp];
  if (h2 > h) h = h2;
  for (int d2 = h; d2 <= lim; d2++) {
    if (phase2(cp, ep, mp, d1, d2, lf)) {
      best = d1 + d2 + vk, have = 1;
      for (int i = 0; i < d1 + d2; i++) BEST_PATH[i] = PATH[i];
      return;
    }
    if (nodes > cap && have) return;
  }
}

// Scratch, a row of 18 per depth.
static int KM[64 * 18], KX[64 * 18], KT[64 * 18], KF[64 * 18], KS[64 * 18], KD[64 * 18], KL[64 * 18], KC[64 * 18];
static int KTA[64 * 18], KFA[64 * 18], KSA[64 * 18], KDA[64 * 18], KTB[64 * 18], KFB[64 * 18], KSB[64 * 18], KDB[64 * 18];

void phase1(int tw, int fl, int ss, int cp, int ta, int fa, int sa, int tb, int fb, int sb, int du, int da, int db,
            int depth, int togo, int lf) {
  const int t18 = tw * 18, f18 = fl * 18, s18 = ss * 18, c18 = cp * 18, rest = best - vk - depth - 1, o = depth * 18;
  const int su = du * 4, sa3 = da * 4, sb3 = db * 4;
  int n = o;
  for (int m = 0; m < 18; m++) {
    int f = FACE[m];
    if (f == lf || f == lf - 3) {
      m += 2;
      continue;
    }
    int tw2 = TW[t18 + m], fl2 = FL[f18 + m], ss2 = SS[s18 + m];
    KM[n] = m, KT[n] = tw2, KF[n] = fl2, KS[n] = ss2;
    KX[n++] = p1x(tw2, fl2, SLICE[ss2]);
  }
  int e = o;
  for (int i = o; i < n; i++) {
    int d = CH[su + p1(KX[i])];
    KD[i] = d, KL[e] = i;
    e += d < togo;
  }
  for (int j = o; j < e; j++) {
    int i = KL[j], ma = MA[KM[i]], t = TW[ta * 18 + ma], f = FL[fa * 18 + ma], s = SL[sa * 18 + ma];
    KTA[i] = t, KFA[i] = f, KSA[i] = s, KX[i] = p1x(t, f, s);
  }
  int e2 = o;
  for (int j = o; j < e; j++) {
    int i = KL[j], d = CH[sa3 + p1(KX[i])];
    KDA[i] = d, KL[e2] = i;
    e2 += d < rest;
  }
  for (int j = o; j < e2; j++) {
    int i = KL[j], mb = MB[KM[i]], t = TW[tb * 18 + mb], f = FL[fb * 18 + mb], s = SL[sb * 18 + mb];
    KTB[i] = t, KFB[i] = f, KSB[i] = s, KX[i] = p1x(t, f, s);
  }
  e = o;
  for (int j = o; j < e2; j++) {
    int i = KL[j], d = CH[sb3 + p1(KX[i])];
    KDB[i] = d, KL[e] = i;
    e += d < rest;
  }
  for (int j = o; j < e; j++) {
    int i = KL[j], cp2 = CP[c18 + KM[i]];
    KC[i] = cp2, KX[i] = CLS[cp2] * 2187 + TWC[KT[i] * NS + SYM[cp2]];
  }
  e2 = o;
  for (int j = o; j < e; j++) {
    int i = KL[j], k = KX[i];
    KL[e2] = i;
    e2 += ((CD[k >> 1] >> ((k & 1) << 2)) & 15) < rest;
  }
  // Children closest to H on all three axes first: a solution, if there is one, tends to be met sooner.
  for (int j = o + 1; j < e2; j++) {
    int i = KL[j], key = KD[i] + KDA[i] + KDB[i], q = j - 1;
    for (; q >= o && KD[KL[q]] + KDA[KL[q]] + KDB[KL[q]] > key; q--) KL[q + 1] = KL[q];
    KL[q + 1] = i;
  }
  for (int j = o; j < e2; j++) {
    int i = KL[j], m = KM[i];
    PATH[depth] = m;
    nodes++;
    if (togo > 1)
      phase1(KT[i], KF[i], KS[i], KC[i], KTA[i], KFA[i], KSA[i], KTB[i], KFB[i], KSB[i], KD[i], KDA[i], KDB[i], depth + 1,
             togo - 1, FACE[m]);
    else if (!IN_H[m])
      endPhase1(KC[i], KS[i], depth + 1, FACE[m]);
    if (nodes > cap && have) return;
  }
}

// Phase 1's distance table, out to depth pd: P (entry c * RW + t, two bits: depth mod 3, 3 unreached) from the
// classes' moves (CMV, SMV), the twist under a move then a symmetry (TP) and the classes' self-symmetries (stabilizer s
// of class c at STB[SOFF[c]..SOFF[c+1]]). Forwards from listed entries while there are few, then a row at a time,
// then backwards. Two lists of up to cap entries make the scratch.
static u8 *BP;
static const u16 *BTWC;
static const int *SOFF;
static const u8 *STB;
static inline int bget(int i) { return (BP[i >> 2] >> ((i & 3) << 1)) & 3; }
static inline void bput(int i, int v) { BP[i >> 2] ^= (3 ^ v) << ((i & 3) << 1); }
static int *NEXT, NN;
static int bmark(int c, int t, int v) {
  int k = 0, j = c * RW + t;
  if (bget(j) == 3) {
    bput(j, v), k++;
    if (NEXT) NEXT[NN++] = j;
  }
  for (int q = SOFF[c]; q < SOFF[c + 1]; q++)
    if (bget(j = c * RW + BTWC[t * NS + STB[q]]) == 3) {
      bput(j, v), k++;
      if (NEXT) NEXT[NN++] = j;
    }
  return k;
}
void buildP1(u8 *P, const u16 *CMV, const u8 *SMV, const u16 *TP, const u16 *twc, const int *soff, const u8 *stb,
             int ncl, int pd, int *l1, int *l2) {
  BP = P, BTWC = twc, SOFF = soff, STB = stb;
  int *front = l1, nf = 0;
  NEXT = front, NN = 0;
  bmark(0, 0, 0);
  nf = NN;
  for (int d = 0; d < pd; d++) {
    const int nv = (d + 1) % 3, dm = d % 3;
    if (d < 8) {
      int *next = front == l1 ? l2 : l1;
      NEXT = d < 7 ? next : 0, NN = 0;
      for (int q = 0; q < nf; q++) {
        int i = front[q], c = i / RW, t = i - c * RW;
        for (int m = 0; m < 18; m++) bmark(CMV[c * 18 + m], TP[(m * NS + SMV[c * 18 + m]) * 2187 + t], nv);
      }
      front = next, nf = NN;
      continue;
    }
    NEXT = 0;
    int row[2187];
    for (int c = 0; c < ncl; c++) {
      const int b = c * RW;
      if (d == 8) {
        int n = 0;
        for (int t = 0; t < 2187; t++)
          if (bget(b + t) == dm) row[n++] = t;
        for (int m = 0; n && m < 18; m++) {
          const int c2 = CMV[c * 18 + m], tp = (m * NS + SMV[c * 18 + m]) * 2187;
          for (int k = 0; k < n; k++) bmark(c2, TP[tp + row[k]], nv);
        }
      } else {
        for (int t = 0; t < 2187; t++) {
          if (bget(b + t) != 3) continue;
          for (int m = 0; m < 18; m++)
            if (bget(CMV[c * 18 + m] * RW + TP[(m * NS + SMV[c * 18 + m]) * 2187 + t]) == dm) {
              bmark(c, t, nv);
              break;
            }
        }
      }
    }
  }
}

// The corners' distance to solved, by corner permutation class c (representative rep[c], self-symmetries at
// stb[soff[c]..soff[c + 1]]) and twist conjugated to it: cd, a byte an entry (scratch), packed two to a byte into out.
// Forwards from each depth's entries, then, once a quarter is reached, backwards.
static u8 *CDB;
static int cdset(int c, int t, int d) {
  int k = 0, j = c * 2187 + t;
  if (CDB[j] == 255) CDB[j] = d, k++;
  for (int q = SOFF[c]; q < SOFF[c + 1]; q++)
    if (CDB[j = c * 2187 + BTWC[t * NS + STB[q]]] == 255) CDB[j] = d, k++;
  return k;
}
void buildCD(u8 *cd, u8 *out, const u16 *cpm, const u16 *cls, const u8 *sym, const u16 *rep, const u16 *tw,
             const u16 *twc, const int *soff, const u8 *stb, int nc) {
  CDB = cd, BTWC = twc, SOFF = soff, STB = stb;
  const int n = nc * 2187;
  for (int i = 0; i < n; i++) cd[i] = 255;
  cdset(0, 0, 0);
  for (int d = 0, done = 1, grew = 1; grew; d++) {
    const int back = done > n / 4;
    grew = 0;
    for (int i = 0; i < n; i++) {
      if (back ? cd[i] != 255 : cd[i] != d) continue;
      const int c = i / 2187, t = i - c * 2187, r = rep[c];
      for (int m = 0; m < 18; m++) {
        const int cp = cpm[r * 18 + m], j = cls[cp] * 2187 + twc[tw[t * 18 + m] * NS + sym[cp]];
        if (back) {
          if (cd[j] == d) {
            grew += cdset(c, t, d + 1);
            break;
          }
        } else if (cd[j] == 255) {
          const int c2 = j / 2187;
          grew += cdset(c2, j - c2 * 2187, d + 1);
        }
      }
    }
    done += grew;
  }
  for (int i = 0; i < n; i += 2) out[i >> 1] = cd[i] | (i + 1 < n ? cd[i + 1] << 4 : 0);
}

// Flip and slice (slice * 2048 + flip) up to the 16 symmetries (move m under symmetry s is mu[s * 18 + m]): fsx the
// class << 4 | the symmetry taking it to the class's representative (its least conjugate), reps the representatives,
// self each one's self-symmetries (bit s). A breadth-first tree (ord, parent par, move pm) gives each symmetry's
// conjugates (cs) in one pass; least (least conjugate << 4 | its symmetry) is scratch. Returns the number of classes.
int buildFS(int *fsx, int *reps, u16 *self, const u16 *sl, const u16 *fl, const i8 *mu, int *ord, int *par, u8 *pm,
            int *least, int *cs) {
  const int n = 495 * 2048;
  for (int x = 0; x < n; x++) par[x] = -1, least[x] = x << 4, self[x] = 0;
  par[0] = 0, ord[0] = 0, cs[0] = 0;
  int qt = 1;
  for (int qh = 0; qh < qt; qh++) {
    const int x = ord[qh], s18 = (x >> 11) * 18, f18 = (x & 2047) * 18;
    for (int m = 0; m < 18; m++) {
      const int y = sl[s18 + m] * 2048 + fl[f18 + m];
      if (par[y] < 0) par[y] = x, pm[y] = m, ord[qt++] = y;
    }
  }
  self[0] = 0xfffe;
  for (int s = 1; s < NS; s++) {
    const i8 *mm = mu + s * 18;
    for (int k = 1; k < n; k++) {
      const int y = ord[k], cx = cs[par[y]], m = mm[pm[y]];
      const int v = cs[y] = sl[(cx >> 11) * 18 + m] * 2048 + fl[(cx & 2047) * 18 + m];
      if (v < least[y] >> 4) least[y] = v << 4 | s;
      if (v == y) self[y] |= 1 << s;
    }
  }
  int nc = 0;
  for (int x = 0; x < n; x++) {
    const int lv = least[x] >> 4;
    if (lv == x) fsx[x] = nc << 4, reps[nc++] = x;
    else fsx[x] = (fsx[lv] & ~15) | (least[x] & 15);
  }
  return nc;
}

// One view's search at phase-1 depth d1 (0: straight to phase 2).
void search(int tw, int fl, int ss, int cp, int ta, int fa, int sa, int tb, int fb, int sb, int du, int da, int db,
            int d1) {
  if (d1 == 0) endPhase1(cp, ss, 0, -1);
  else phase1(tw, fl, ss, cp, ta, fa, sa, tb, fb, sb, du, da, db, 0, d1, -1);
}
