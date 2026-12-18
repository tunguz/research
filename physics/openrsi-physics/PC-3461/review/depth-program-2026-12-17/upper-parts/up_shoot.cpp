// up_shoot.cpp -- validated half-shots and a parametric Krawczyk test for the fixed-interval
// gluing system of ODD_PEAKS.md section 1 (two regular half-profiles joined at x = 0).
//
// Arithmetic.  Intervals of IEEE binary64 numbers.  Every operation is evaluated in
// round-to-nearest and then widened by one unit in the last place in each direction with
// std::nextafter.  Since a round-to-nearest result lies within half an ulp of the exact result,
// the widened interval contains the exact result.  Upper bounds on nonnegative quantities are
// rounded up the same way.  Compile with -ffp-contract=off and without fast-math.
//
// Jets.  Every Taylor coefficient is a first-order jet (value, gradient with respect to the four
// axis data g,u,a,e) of intervals.  Inputs may be intervals, so the outputs enclose the values
// and the Jacobian over a whole box of inputs.
//
// Taylor remainders.  The recursion and the tail test are those of ODD_PEAKS.md section 3
// (verify_odd_peaks.py: chart() and tails()), with the submultiplicative first-jet norm
//     |v| + sigma * sum_i |d_i|,   sigma = 2^-16,
// in place of the second-jet norm.  A norm error D bounds the value error by D and each gradient
// error by D/sigma.  The tail test proves strict bounds on the sums of the norms of all omitted
// coefficients by induction on partial sums (no convergence assumption).
//
// Positivity.  On every step Q and G are enclosed on 16 subintervals of the step by interval
// Horner evaluation plus the tail bound and must be positive (on the axis step Q/xi is tested).
// Zeros of Y are counted as in verify_odd_peaks.py zeros(): a subinterval with Y of one sign
// contributes 0; one with Y' = G w of one sign and Y of strict opposite signs at its ends
// contributes 1; otherwise it is bisected (depth limit -> failure).
#include <cmath>
#include <cstdio>
#include <cstring>
#include <algorithm>
#include <vector>

static inline double dn(double x) { return std::nextafter(x, -INFINITY); }
static inline double up(double x) { return std::nextafter(x, INFINITY); }

struct I {
  double lo, hi;
};
static inline I mkI(double x) { return {x, x}; }
static inline I mkI2(double a, double b) { return {a, b}; }
static inline I operator+(I a, I b) { return {dn(a.lo + b.lo), up(a.hi + b.hi)}; }
static inline I operator-(I a, I b) { return {dn(a.lo - b.hi), up(a.hi - b.lo)}; }
static inline I operator-(I a) { return {-a.hi, -a.lo}; }
static inline I operator*(I a, I b) {
  double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
  double mn = std::min(std::min(p1, p2), std::min(p3, p4));
  double mx = std::max(std::max(p1, p2), std::max(p3, p4));
  return {dn(mn), up(mx)};
}
static inline I recip(I b) {  // requires 0 not in b
  if (!(b.lo > 0 || b.hi < 0)) return {-INFINITY, INFINITY};
  return {dn(1.0 / b.hi), up(1.0 / b.lo)};
}
static inline double mag(I a) { return std::max(std::fabs(a.lo), std::fabs(a.hi)); }
static inline bool fin(I a) { return std::isfinite(a.lo) && std::isfinite(a.hi) && a.lo <= a.hi; }
// exact small integers and dyadic doubles are passed as point intervals
static inline I sc(double s) { return mkI(s); }
// quotient by an exact positive integer k: multiply by the enclosure of 1/k
static inline I divk(I a, double k) { return a * recip(mkI(k)); }

// upper-rounded nonnegative arithmetic for norms
static inline double ua(double a, double b) { return up(a + b); }
static inline double um(double a, double b) { return up(a * b); }
static inline double ud(double a, double b) { return up(a / b); }  // a>=0, b>0

static const int NV = 7;
struct J {
  I v;
  I d[NV];
};
static inline J jc(I v) {
  J r;
  r.v = v;
  for (int i = 0; i < NV; i++) r.d[i] = mkI(0);
  return r;
}
static inline J operator+(const J &a, const J &b) {
  J r;
  r.v = a.v + b.v;
  for (int i = 0; i < NV; i++) r.d[i] = a.d[i] + b.d[i];
  return r;
}
static inline J operator-(const J &a, const J &b) {
  J r;
  r.v = a.v - b.v;
  for (int i = 0; i < NV; i++) r.d[i] = a.d[i] - b.d[i];
  return r;
}
static inline J operator*(const J &a, const J &b) {
  J r;
  r.v = a.v * b.v;
  for (int i = 0; i < NV; i++) r.d[i] = a.d[i] * b.v + a.v * b.d[i];
  return r;
}
static inline J operator*(I s, const J &a) {
  J r;
  r.v = s * a.v;
  for (int i = 0; i < NV; i++) r.d[i] = s * a.d[i];
  return r;
}
static inline J jinv(const J &a) {
  J r;
  I x = recip(a.v);
  r.v = x;
  I mx2 = -(x * x);
  for (int i = 0; i < NV; i++) r.d[i] = a.d[i] * mx2;
  return r;
}
static const double SIGMA = 1.0 / 65536.0;  // first-jet norm weight
static inline double jnorm(const J &a) {
  double s = 0;
  for (int i = 0; i < NV; i++) s = ua(s, mag(a.d[i]));
  return ua(mag(a.v), um(SIGMA, s));
}
static inline J with_error(const J &a, double err) {
  J r = a;
  r.v = r.v + mkI2(-err, err);
  double e2 = ud(err, SIGMA);
  for (int i = 0; i < NV; i++) r.d[i] = r.d[i] + mkI2(-e2, e2);
  return r;
}
static inline bool jfin(const J &a) {
  if (!fin(a.v)) return false;
  for (int i = 0; i < NV; i++)
    if (!fin(a.d[i])) return false;
  return true;
}

static const int NMAX = 72;
// degree used on the axis step (the regular axis series converges far beyond the first nodes)
static int NAXIS = 60;
extern "C" void set_axis_degree(int n) { NAXIS = n < NMAX ? n : NMAX; }
struct Ser {
  J G[NMAX + 6], Q[NMAX + 6], W[NMAX + 4], Y[NMAX + 4];
};

// state = (G, G', Q, Q', w, Y) at the start of the step (derivatives in t)
static void chart(const J st[6], const J &e, I b, int N, bool axis, Ser &s) {
  s.G[0] = st[0];
  s.G[1] = b * st[1];
  s.Q[0] = st[2];
  s.Q[1] = b * st[3];
  s.W[0] = st[4];
  s.Y[0] = st[5];
  int ax = axis ? 1 : 0;
  J inv = jinv(s.Q[ax]);
  inv = mkI(-1) * inv;
  I b2 = b * b;
  for (int j = 0; j <= N; j++) {
    I c = divk(b2, (double)((j + 1) * (j + 2)));
    s.G[j + 2] = c * (e * s.Y[j]);
    J t = mkI(6) * s.G[j];
    if (j == 0) t.v = t.v - mkI(2);
    s.Q[j + 2] = c * t;
    if (j == N) break;
    J acc = jc(mkI(0));
    for (int k = 0; k <= j; k++) acc = acc + s.G[k] * s.W[j - k];
    s.Y[j + 1] = divk(b, (double)(j + 1)) * acc;
    int m = j + 1 + ax;
    J prod = jc(mkI(0));
    for (int k = 1 + ax; k <= m; k++) prod = prod + mkI((double)(m + 2 * k)) * (s.Q[k] * s.W[m - k]);
    J num = (mkI(10) * b) * s.Y[j + ax] + prod;
    s.W[j + 1] = recip(mkI((double)(m + 2 * ax))) * (inv * num);
  }
  for (int j = N + 1; j <= N + 2; j++) {
    I c = divk(mkI(6) * b2, (double)((j + 1) * (j + 2)));
    s.Q[j + 2] = c * s.G[j];
  }
}

// tail supersolution, returns false on failure.  D = (dg, dg1, dq, dq1, dw, dy)
static bool tails(const Ser &s, const J &e, double bb, int N, bool axis, double D[6]) {
  int ax = axis ? 1 : 0;
  double G[NMAX + 6], Q[NMAX + 6], W[NMAX + 4], Y[NMAX + 4];
  for (int k = 0; k <= N + 2; k++) G[k] = jnorm(s.G[k]);
  for (int k = 0; k <= N + 4; k++) Q[k] = jnorm(s.Q[k]);
  for (int k = 0; k <= N; k++) {
    W[k] = jnorm(s.W[k]);
    Y[k] = jnorm(s.Y[k]);
  }
  double inv = jnorm(jinv(s.Q[ax]));
  if (!std::isfinite(inv)) return false;
  double suffix[NMAX + 6];
  suffix[N + 1] = 0;
  for (int j = N; j >= 0; j--) suffix[j] = ua(W[j], suffix[j + 1]);
  auto high = [&](const double *A, int len, int L) {
    double r = 0;
    for (int k = 0; k < len; k++)
      if (L - k <= N) r = ua(r, um(A[k], suffix[std::max(0, L - k)]));
    return r;
  };
  int p = N + 1 + 3 * ax;
  double A[NMAX + 6];
  for (int k = 0; k <= N + 4; k++) {
    if (k > ax) {
      // Q[k] * (1 + 2(k-ax)/p), rounded up
      A[k] = um(Q[k], ua(1.0, ud(2.0 * (k - ax), (double)p)));
    } else
      A[k] = 0;
  }
  double a0 = high(A, N + 5, N + 1 + ax);
  double y0 = high(G, N + 3, N);
  double end = axis ? 0.0 : Y[N];
  double sx = jnorm(e), sg = 0, sa = 0, sw = 0;
  for (int k = 0; k <= N + 2; k++) sg = ua(sg, G[k]);
  for (int k = 0; k <= N + 4; k++) sa = ua(sa, A[k]);
  for (int k = 0; k <= N; k++) sw = ua(sw, W[k]);
  if (!(um(inv, sa) < 1)) return false;
  double b = up(bb);  // bb is an exact dyadic step, so up(bb) is a safe upper bound
  double dy = 0, dw = 0;
  for (int it = 0; it < 300; it++) {
    double dg1 = ud(um(um(b, sx), dy), (double)(N + 2));
    double dg = ud(um(b, dg1), (double)(N + 3));
    double dq1 = ud(um(um(6.0, b), dg), (double)(N + 4));
    double dq = ud(um(b, dq1), (double)(N + 5));
    double fy = um(ud(b, (double)(N + 1)), ua(ua(y0, um(sg, dw)), um(dg, ua(sw, dw))));
    double t1 = um(ud(um(10.0, b), (double)p), ua(end, dy));
    double t2 = ua(dq, ud(um(um(2.0, b), dq1), (double)p));
    double fw = um(inv, ua(ua(ua(t1, a0), um(sa, dw)), um(t2, ua(sw, dw))));
    if (!std::isfinite(fy) || !std::isfinite(fw)) return false;
    if (fy < dy && fw < dw) {
      D[0] = dg;
      D[1] = dg1;
      D[2] = dq;
      D[3] = dq1;
      D[4] = dw;
      D[5] = dy;
      return true;
    }
    dy = um(fy, 1.01);
    dw = um(fw, 1.01);
    if (dy == 0) dy = 1e-300;
    if (dw == 0) dw = 1e-300;
  }
  return false;
}

// interval Horner of value parts on xi in [lo,hi] (0<=lo<=hi<=1), plus tail ball
static I hornerI(const J *c, int top, I xi, double tail) {
  I v = c[top].v;
  for (int k = top - 1; k >= 0; k--) v = v * xi + c[k].v;
  return v + mkI2(-tail, tail);
}

// sign of Y' = G w on a subinterval (value parts), used for monotonicity
static int ycount(const Ser &s, int N, bool axis, const double D[6], double lo, double hi, int depth,
                  bool &ok) {
  I xi = mkI2(lo, hi);
  I Y = hornerI(s.Y, N, xi, D[5]);
  if (Y.lo > 0 || Y.hi < 0) return 0;
  I G = hornerI(s.G, N + 2, xi, D[0]);
  I W = hornerI(s.W, N, xi, D[4]);
  I GW = G * W;
  if ((GW.lo > 0 || GW.hi < 0)) {
    I ylo = hornerI(s.Y, N, mkI(lo), D[5]);
    I yhi = hornerI(s.Y, N, mkI(hi), D[5]);
    int i = ylo.lo > 0 ? 1 : (ylo.hi < 0 ? -1 : 0);
    int j = yhi.lo > 0 ? 1 : (yhi.hi < 0 ? -1 : 0);
    if (i * j != 0) return (i != j) ? 1 : 0;
  }
  if (depth <= 0) {
    ok = false;
    return 0;
  }
  double mid = 0.5 * (lo + hi);
  return ycount(s, N, axis, D, lo, mid, depth - 1, ok) + ycount(s, N, axis, D, mid, hi, depth - 1, ok);
}

// positivity of G and Q (Q/xi on the axis step) on 16 subintervals
static bool positive(const Ser &s, int N, bool axis, const double D[6]) {
  const int SUB = 16;
  for (int i = 0; i < SUB; i++) {
    I xi = mkI2((double)i / SUB, (double)(i + 1) / SUB);
    I G = hornerI(s.G, N + 2, xi, D[0]);
    if (!(G.lo > 0)) return false;
    I Qv;
    if (axis) {
      // Q/xi = sum_{k>=1} Q_k xi^{k-1}; omitted coefficient sum unchanged
      I v = s.Q[N + 4].v;
      for (int k = N + 3; k >= 1; k--) v = v * xi + s.Q[k].v;
      Qv = v + mkI2(-D[2], D[2]);
    } else
      Qv = hornerI(s.Q, N + 4, xi, D[2]);
    if (!(Qv.lo > 0)) return false;
  }
  return true;
}

// One half shot from the axis with data z = (g,u,a,e) (intervals), over steps (exact dyadic
// lengths in t summing exactly to 1).  Output: the state (Q, Q', G, G', Y, w) at t = 1 as jets.
// flags: bit0 = positivity checks, bit1 = count Y zeros.  Returns 0 on success, else an error code.
// Adaptive mesh: if nsteps < 0, steps are chosen here (dyadic multiples of 2^-14, at most hmax=-nsteps/1024,
// at most half the elapsed distance, halved until the tail bound is below tol) and written to steps_out;
// the number of steps is returned through *nused.  The mesh choice itself needs no justification.
static int half_core(const double *zlo, const double *zhi, int N, int nsteps, const double *steps, int flags,
                     double tol, double *steps_out, int *nused, double *out_lo, double *out_hi, int *yzeros);
static double g_plan_fail_t = -1;
static int g_plan_fail_k = -1;
extern "C" double plan_fail_t() { return g_plan_fail_t + 1000.0 * g_plan_fail_k; }
extern "C" int half_shot(const double *zlo, const double *zhi, int N, int nsteps, const double *steps,
                         int flags, double *out_lo, double *out_hi, int *yzeros) {
  int nu = 0;
  return half_core(zlo, zhi, N, nsteps, steps, flags, 0, nullptr, &nu, out_lo, out_hi, yzeros);
}
extern "C" int half_plan(const double *zlo, const double *zhi, int N, double hmax, double tol, double *steps_out,
                         int maxsteps, int *nused) {
  double olo[30], ohi[30];
  int z = 0;
  *nused = maxsteps;
  return half_core(zlo, zhi, N, -1, &hmax, 0, tol, steps_out, nused, olo, ohi, &z);
}
static int half_core(const double *zlo, const double *zhi, int N, int nsteps, const double *steps, int flags,
                     double tol, double *steps_out, int *nused, double *out_lo, double *out_hi, int *yzeros) {
  bool adaptive = nsteps < 0;
  double hmax = adaptive ? steps[0] : 0;
  int maxsteps = adaptive ? *nused : nsteps;
  if (N > NMAX) return 90;
  J g, u, a, e;
  J zz[4];
  for (int i = 0; i < 4; i++) {
    zz[i] = jc(mkI2(zlo[i], zhi[i]));
    zz[i].d[i] = mkI(1);
  }
  g = zz[0];
  u = zz[1];
  a = zz[2];
  e = zz[3];
  J st[6];
  st[0] = g;
  st[1] = u;
  st[2] = jc(mkI(0));
  st[3] = a;
  st[4] = jc(mkI(1));
  st[5] = mkI(-0.3) * a;  // -3a/10: replaced below by an exact enclosure
  st[5] = (recip(mkI(10)) * mkI(-3)) * a;
  static thread_local Ser s;
  int zeros = 0;
  double tsum = 0;
  const double QUANT = 1.0 / 16384.0;
  int Nreg = N;
  for (int k = 0; k < maxsteps; k++) {
    bool axis = (k == 0);
    N = axis ? NAXIS : Nreg;
    double hk;
    double D[6];
    if (!adaptive) {
      hk = steps[k];
      chart(st, e, mkI(hk), N, axis, s);
      if (!tails(s, e, hk, N, axis, D)) return 10;
    } else {
      double rem = 1.0 - tsum;  // exact: tsum is a multiple of QUANT
      hk = std::min(hmax, rem);
      if (k > 0) hk = std::min(hk, tsum);
      hk = std::floor(hk / QUANT) * QUANT;
      if (hk <= 0) hk = QUANT;
      bool good = false;
      // plan with the jets used by the multiple-shooting system: on regular steps the jets are
      // taken with respect to the state at the start of the step and e (identity derivatives)
      J ee = e;
      if (!axis) {
        for (int c = 0; c < 6; c++) {
          st[c] = jc(st[c].v);
          st[c].d[c] = mkI(1);
        }
        ee = jc(e.v);
        ee.d[6] = mkI(1);
      }
      while (hk >= QUANT) {
        chart(st, ee, mkI(hk), N, axis, s);
        if (tails(s, ee, hk, N, axis, D)) {
          double mx = 0;
          for (int c = 0; c < 6; c++) mx = std::max(mx, D[c]);
          if (mx <= tol) {
            good = true;
            break;
          }
        }
        hk = std::floor(0.5 * hk / QUANT) * QUANT;
      }
      if (!good) {
        g_plan_fail_t = tsum;
        g_plan_fail_k = k;
        return 11;
      }
      steps_out[k] = hk;
    }
    I b = mkI(hk);
    if (flags & 1) {
      if (!positive(s, N, axis, D)) return 20;
    }
    if (flags & 2) {
      bool ok = true;
      zeros += ycount(s, N, axis, D, 0.0, 1.0, 22, ok);
      if (!ok) return 30;
    }
    // new state at xi = 1
    J sG = jc(mkI(0)), sQ = jc(mkI(0)), sW = jc(mkI(0)), sY = jc(mkI(0)), dG = jc(mkI(0)), dQ = jc(mkI(0));
    for (int j = 0; j <= N + 2; j++) sG = sG + s.G[j];
    for (int j = 0; j <= N + 4; j++) sQ = sQ + s.Q[j];
    for (int j = 0; j <= N; j++) {
      sW = sW + s.W[j];
      sY = sY + s.Y[j];
    }
    I ib = recip(b);
    for (int j = 1; j <= N + 2; j++) dG = dG + mkI((double)j) * s.G[j];
    for (int j = 1; j <= N + 4; j++) dQ = dQ + mkI((double)j) * s.Q[j];
    dG = ib * dG;
    dQ = ib * dQ;
    st[0] = with_error(sG, D[0]);
    st[1] = with_error(dG, D[1]);
    st[2] = with_error(sQ, D[2]);
    st[3] = with_error(dQ, D[3]);
    st[4] = with_error(sW, D[4]);
    st[5] = with_error(sY, D[5]);
    for (int c = 0; c < 6; c++)
      if (!jfin(st[c])) return 40;
    tsum += hk;
    if (adaptive && tsum == 1.0) {
      *nused = k + 1;
      break;
    }
  }
  if (tsum != 1.0) return 50;
  // output order (Q, Q', G, G', Y, w)
  const int map[6] = {2, 3, 0, 1, 5, 4};
  for (int c = 0; c < 6; c++) {
    const J &q = st[map[c]];
    out_lo[c * 5] = q.v.lo;
    out_hi[c * 5] = q.v.hi;
    for (int i = 0; i < 4; i++) {
      out_lo[c * 5 + 1 + i] = q.d[i].lo;
      out_hi[c * 5 + 1 + i] = q.d[i].hi;
    }
  }
  if (yzeros) *yzeros = zeros;
  return 0;
}

// K = 2 g P0 [ -3 a^3 e/10 + 2 (1-g)(P0 - g) ],  P0 = a u + 2 g (1-g): value and gradient jets
static J kjet(const J &g, const J &u, const J &a, const J &e) {
  J one = jc(mkI(1));
  J P0 = a * u + mkI(2) * (g * (one - g));
  J t1 = (recip(mkI(10)) * mkI(-3)) * (a * a * a * e);
  J t2 = mkI(2) * ((one - g) * (P0 - g));
  return mkI(2) * (g * P0 * (t1 + t2));
}

extern "C" int kvalue(const double *zlo, const double *zhi, double *out_lo, double *out_hi) {
  J zz[4];
  for (int i = 0; i < 4; i++) {
    zz[i] = jc(mkI2(zlo[i], zhi[i]));
    zz[i].d[i] = mkI(1);
  }
  J K = kjet(zz[0], zz[1], zz[2], zz[3]);
  J one = jc(mkI(1));
  J P0 = zz[2] * zz[1] + mkI(2) * (zz[0] * (one - zz[0]));
  out_lo[0] = K.v.lo;
  out_hi[0] = K.v.hi;
  for (int i = 0; i < 4; i++) {
    out_lo[1 + i] = K.d[i].lo;
    out_hi[1 + i] = K.d[i].hi;
  }
  out_lo[5] = P0.v.lo;
  out_hi[5] = P0.v.hi;
  return 0;
}

// ---------------------------------------------------------------------------------------------
// The glued system in the variables X = (gL,uL,aL,eL,gR,uR,aR,c), eR = c eL (exp2_core.py):
//   F = (QL-QR, Q'L+Q'R, GL-GR, G'L+G'R, YL - c YR, wL + c wR, K(zL) - Kpar)
// Evaluate F and its 7x8 Jacobian (columns: X) over the box X (intervals).  Kpar enters only
// through the last component (its derivative is -1).
// Returns 0 on success.  F_lo/hi: 7, D_lo/hi: 7x8 row-major.
extern "C" int glue_eval(const double *Xlo, const double *Xhi, double Klo, double Khi, int N, int nl,
                         const double *stepsL, int nr, const double *stepsR, int flags, double *F_lo,
                         double *F_hi, double *D_lo, double *D_hi, int *zl, int *zr) {
  I X[8];
  for (int i = 0; i < 8; i++) X[i] = mkI2(Xlo[i], Xhi[i]);
  I eR = X[7] * X[3];
  double zlo[4] = {X[0].lo, X[1].lo, X[2].lo, X[3].lo}, zhi[4] = {X[0].hi, X[1].hi, X[2].hi, X[3].hi};
  double rlo[4] = {X[4].lo, X[5].lo, X[6].lo, eR.lo}, rhi[4] = {X[4].hi, X[5].hi, X[6].hi, eR.hi};
  double Llo[30], Lhi[30], Rlo[30], Rhi[30];
  int st = half_shot(zlo, zhi, N, nl, stepsL, flags, Llo, Lhi, zl);
  if (st) return 100 + st;
  st = half_shot(rlo, rhi, N, nr, stepsR, flags, Rlo, Rhi, zr);
  if (st) return 200 + st;
  auto LI = [&](int c, int k) { return mkI2(Llo[c * 5 + k], Lhi[c * 5 + k]); };
  auto RI = [&](int c, int k) { return mkI2(Rlo[c * 5 + k], Rhi[c * 5 + k]); };
  // residuals: coefficient of the right state in each equation
  I cR[6] = {mkI(-1), mkI(1), mkI(-1), mkI(1), -X[7], X[7]};
  I F[7];
  I Dm[7][8];
  for (int r = 0; r < 7; r++)
    for (int k = 0; k < 8; k++) Dm[r][k] = mkI(0);
  for (int r = 0; r < 6; r++) {
    F[r] = LI(r, 0) + cR[r] * RI(r, 0);
    for (int k = 0; k < 4; k++) Dm[r][k] = LI(r, 1 + k);
    for (int k = 0; k < 3; k++) Dm[r][4 + k] = cR[r] * RI(r, 1 + k);
    // eR = c eL
    Dm[r][3] = Dm[r][3] + cR[r] * (RI(r, 4) * X[7]);
    Dm[r][7] = cR[r] * (RI(r, 4) * X[3]);
  }
  Dm[4][7] = Dm[4][7] - RI(4, 0);
  Dm[5][7] = Dm[5][7] + RI(5, 0);
  // K row
  J zz[4];
  for (int i = 0; i < 4; i++) {
    zz[i] = jc(X[i]);
    zz[i].d[i] = mkI(1);
  }
  J K = kjet(zz[0], zz[1], zz[2], zz[3]);
  F[6] = K.v - mkI2(Klo, Khi);
  for (int k = 0; k < 4; k++) Dm[6][k] = K.d[k];
  for (int r = 0; r < 7; r++) {
    if (!fin(F[r])) return 300;
    F_lo[r] = F[r].lo;
    F_hi[r] = F[r].hi;
    for (int k = 0; k < 8; k++) {
      if (!fin(Dm[r][k])) return 301;
      D_lo[r * 8 + k] = Dm[r][k].lo;
      D_hi[r * 8 + k] = Dm[r][k].hi;
    }
  }
  return 0;
}

// Single-shooting Krawczyk with K as a parameter (7 equations).  Kept for the record: it is NOT used
// by the certificates, because single shooting suffers from the wrapping effect (see README).
// Interval matrix-vector helpers for the Krawczyk test (done here so that all rounding is outward).
// Inputs:
//   jfix: index of the fixed (parameter) coordinate in X (0..7)
//   xc[8]: centre (point), with xc[jfix] = centre of the parameter interval
//   S = [slo, shi]: parameter interval of coordinate jfix
//   Kc, [Klo, Khi]: centre and interval of the level
//   r[8]: radii of the unknown box around xc (r[jfix] ignored)
//   C[7x7]: preconditioner (doubles, any)
//   Fc (7 intervals): F at (xc, Kc), from glue_eval with a point box
//   D (7x8 intervals): Jacobian over the full box (Y x S)
// Output: kr_lo/hi[7]: Krawczyk image (in unknown order, i.e. X without jfix);
//         returns 1 if the image lies in the interior of the box, else 0.
//   If sfix is finite (sflag=1), the parameter is restricted to the point sfix (junction).
extern "C" int krawczyk(int jfix, const double *xc, double slo, double shi, double Kc, double Klo, double Khi,
                        const double *r, const double *C, const double *Fc_lo, const double *Fc_hi,
                        const double *D_lo, const double *D_hi, const double *Ylo_in, const double *Yhi_in,
                        double *kr_lo, double *kr_hi, double *qnorm) {
  int idx[7];
  int m = 0;
  for (int k = 0; k < 8; k++)
    if (k != jfix) idx[m++] = k;
  I Y[7];
  for (int i = 0; i < 7; i++) Y[i] = mkI2(Ylo_in[i], Yhi_in[i]);
  // residual at the centre, including the parameter variation (mean value form):
  //   F(yc; s, K) in Fc + D[:,jfix] (s - sc) + e7 * (-(K - Kc))
  I sdev = mkI2(slo, shi) - mkI(xc[jfix]);
  I kdev = mkI2(Klo, Khi) - mkI(Kc);
  I Fr[7];
  for (int i = 0; i < 7; i++) {
    Fr[i] = mkI2(Fc_lo[i], Fc_hi[i]) + mkI2(D_lo[i * 8 + jfix], D_hi[i * 8 + jfix]) * sdev;
    if (i == 6) Fr[i] = Fr[i] - kdev;
  }
  // CF
  I CF[7];
  for (int i = 0; i < 7; i++) {
    I acc = mkI(0);
    for (int k = 0; k < 7; k++) acc = acc + mkI(C[i * 7 + k]) * Fr[k];
    CF[i] = acc;
  }
  // M = I - C Dy ;  dev = Y - yc
  double qmax = 0;
  I dev[7];
  for (int k = 0; k < 7; k++) dev[k] = Y[k] - mkI(xc[idx[k]]);
  int inside = 1;
  for (int i = 0; i < 7; i++) {
    I acc = mkI(0);
    double rowsum = 0;
    for (int k = 0; k < 7; k++) {
      I cd = mkI(0);
      for (int t = 0; t < 7; t++) cd = cd + mkI(C[i * 7 + t]) * mkI2(D_lo[t * 8 + idx[k]], D_hi[t * 8 + idx[k]]);
      I Mik = mkI(i == k ? 1.0 : 0.0) - cd;
      acc = acc + Mik * dev[k];
      rowsum = ua(rowsum, mag(Mik));
    }
    qmax = std::max(qmax, rowsum);
    I kr = mkI(xc[idx[i]]) - CF[i] + acc;
    kr_lo[i] = kr.lo;
    kr_hi[i] = kr.hi;
    if (!(kr.lo > Y[i].lo && kr.hi < Y[i].hi)) inside = 0;
  }
  *qnorm = qmax;
  return inside;
}


// =============================================================================================
// Multiple shooting.  One Taylor step (axis step from the data (g,u,a,e), or a regular step from a
// state box), with first-order jets: on the axis step the jet slots 0..3 are (g,u,a,e); on a
// regular step the slots 0..5 are the state (G,G',Q,Q',w,Y) at the start and slot 6 is e.
// Returns 0 on success; out = state at the end of the step (jets).
static int one_step(const J st[6], const J &e, double hk, bool axis, int N, int flags, J out[6], int *zeros) {
  static thread_local Ser s;
  double D[6];
  if (axis) N = NAXIS;
  chart(st, e, mkI(hk), N, axis, s);
  if (!tails(s, e, hk, N, axis, D)) return 10;
  if (flags & 1)
    if (!positive(s, N, axis, D)) return 20;
  if (flags & 2) {
    bool ok = true;
    *zeros += ycount(s, N, axis, D, 0.0, 1.0, 22, ok);
    if (!ok) return 30;
  }
  J sG = jc(mkI(0)), sQ = jc(mkI(0)), sW = jc(mkI(0)), sY = jc(mkI(0)), dG = jc(mkI(0)), dQ = jc(mkI(0));
  for (int j = 0; j <= N + 2; j++) sG = sG + s.G[j];
  for (int j = 0; j <= N + 4; j++) sQ = sQ + s.Q[j];
  for (int j = 0; j <= N; j++) {
    sW = sW + s.W[j];
    sY = sY + s.Y[j];
  }
  I ib = recip(mkI(hk));
  for (int j = 1; j <= N + 2; j++) dG = dG + mkI((double)j) * s.G[j];
  for (int j = 1; j <= N + 4; j++) dQ = dQ + mkI((double)j) * s.Q[j];
  dG = ib * dG;
  dQ = ib * dQ;
  out[0] = with_error(sG, D[0]);
  out[1] = with_error(dG, D[1]);
  out[2] = with_error(sQ, D[2]);
  out[3] = with_error(dQ, D[3]);
  out[4] = with_error(sW, D[4]);
  out[5] = with_error(sY, D[5]);
  for (int c = 0; c < 6; c++)
    if (!jfin(out[c])) return 40;
  return 0;
}

// Layout of the full vector V (length M = 8 + 6 (nL-1) + 6 (nR-1)):
//   V[0..7] = X = (gL,uL,aL,eL,gR,uR,aR,c); then the left nodes (state at the end of left steps
//   1..nL-1), then the right nodes; each node is (G,G',Q,Q',w,Y).
// Equations (M-1 rows): left node equations, right node equations, 6 glue equations, K equation.
// F and the full Jacobian (M-1) x M are enclosed over the box V x [K].
//
// A derivative with respect to "e" of one half is distributed to the columns ecol[i] with the
// interval multipliers emul[i] (left: eL with 1; right: eR = c eL, so eL with c and c with eL).
// map (G,G',Q,Q',w,Y) -> glue order (Q,Q',G,G',Y,w)
static const int GMAP[6] = {2, 3, 0, 1, 5, 4};

static void addD(I *Dm, int M, int row, int col, I v) { Dm[row * M + col] = Dm[row * M + col] + v; }

static int half_ms(const I *V, int dcol[3], I e, int necol, const int *ecol, const I *emul, int base, int n,
                   const double *steps, int N, int flags, int row0, I *F, I *Dm, int M, J fin[6], int fcols[6],
                   int *zeros) {
  J z[4];
  I zd[4] = {V[dcol[0]], V[dcol[1]], V[dcol[2]], e};
  for (int i = 0; i < 4; i++) {
    z[i] = jc(zd[i]);
    z[i].d[i] = mkI(1);
  }
  J st[6];
  st[0] = z[0];
  st[1] = z[1];
  st[2] = jc(mkI(0));
  st[3] = z[2];
  st[4] = jc(mkI(1));
  st[5] = (recip(mkI(10)) * mkI(-3)) * z[2];
  J out[6];
  int stt = one_step(st, z[3], steps[0], true, N, flags, out, zeros);
  if (stt) return stt;
  // slot -> column for the current jets; -1 means e
  int cols[7] = {dcol[0], dcol[1], dcol[2], -1, -3, -3, -3};
  int row = row0;
  for (int k = 1; k < n; k++) {
    int nb = base + 6 * (k - 1);
    for (int c = 0; c < 6; c++) {
      F[row + c] = V[nb + c] - out[c].v;
      addD(Dm, M, row + c, nb + c, mkI(1));
      for (int sl = 0; sl < 7; sl++) {
        if (cols[sl] == -3) continue;
        I val = -out[c].d[sl];
        if (cols[sl] >= 0)
          addD(Dm, M, row + c, cols[sl], val);
        else
          for (int i = 0; i < necol; i++) addD(Dm, M, row + c, ecol[i], emul[i] * val);
      }
    }
    row += 6;
    J st2[6];
    for (int c = 0; c < 6; c++) {
      st2[c] = jc(V[nb + c]);
      st2[c].d[c] = mkI(1);
    }
    J ee = jc(e);
    ee.d[6] = mkI(1);
    stt = one_step(st2, ee, steps[k], false, N, flags, out, zeros);
    if (stt) return stt;
    for (int sl = 0; sl < 6; sl++) cols[sl] = nb + sl;
    cols[6] = -1;
  }
  for (int c = 0; c < 6; c++) fin[c] = out[c];
  return 0;
}


extern "C" int ms_eval(int M, const double *Vlo, const double *Vhi, double Klo, double Khi, int N, int nL,
                       const double *stepsL, int nR, const double *stepsR, int flags, double *F_lo, double *F_hi,
                       double *D_lo, double *D_hi, int *zl, int *zr) {
  if (M != 8 + 6 * (nL - 1) + 6 * (nR - 1)) return 1;
  std::vector<I> V(M), F(M - 1), Dm((size_t)(M - 1) * M);
  for (int i = 0; i < M; i++) V[i] = mkI2(Vlo[i], Vhi[i]);
  for (auto &d : Dm) d = mkI(0);
  for (auto &f : F) f = mkI(0);
  // left half
  int dl[3] = {0, 1, 2};
  int ecl[1] = {3};
  I eml[1] = {mkI(1)};
  J finL[6], finR[6];
  int fcL[6], fcR[6];
  *zl = 0;
  *zr = 0;
  int st = half_ms(V.data(), dl, V[3], 1, ecl, eml, 8, nL, stepsL, N, flags, 0, F.data(), Dm.data(), M, finL, fcL, zl);
  if (st) return 100 + st;
  // columns of the final jets of the left half
  int cL[7];
  if (nL == 1) {
    int t[7] = {0, 1, 2, -1, -3, -3, -3};
    std::memcpy(cL, t, sizeof t);
  } else {
    int nb = 8 + 6 * (nL - 2);
    for (int i = 0; i < 6; i++) cL[i] = nb + i;
    cL[6] = -1;
  }
  int dr[3] = {4, 5, 6};
  int ecr[2] = {3, 7};
  I eR = V[7] * V[3];
  I emr[2] = {V[7], V[3]};
  int baseR = 8 + 6 * (nL - 1);
  st = half_ms(V.data(), dr, eR, 2, ecr, emr, baseR, nR, stepsR, N, flags, 6 * (nL - 1), F.data(), Dm.data(), M,
               finR, fcR, zr);
  if (st) return 200 + st;
  int cR[7];
  if (nR == 1) {
    int t[7] = {4, 5, 6, -1, -3, -3, -3};
    std::memcpy(cR, t, sizeof t);
  } else {
    int nb = baseR + 6 * (nR - 2);
    for (int i = 0; i < 6; i++) cR[i] = nb + i;
    cR[6] = -1;
  }
  int row = 6 * (nL - 1) + 6 * (nR - 1);
  // glue: residual r = L_gl + coef * R_gl with coef = (-1, 1, -1, 1, -c, c)
  I coef[6] = {mkI(-1), mkI(1), mkI(-1), mkI(1), -V[7], V[7]};
  for (int r = 0; r < 6; r++) {
    const J &Lj = finL[GMAP[r]];
    const J &Rj = finR[GMAP[r]];
    F[row + r] = Lj.v + coef[r] * Rj.v;
    for (int sl = 0; sl < 7; sl++) {
      if (cL[sl] == -3) continue;
      I v = Lj.d[sl];
      if (cL[sl] >= 0)
        addD(Dm.data(), M, row + r, cL[sl], v);
      else
        addD(Dm.data(), M, row + r, 3, v);
    }
    for (int sl = 0; sl < 7; sl++) {
      if (cR[sl] == -3) continue;
      I v = coef[r] * Rj.d[sl];
      if (cR[sl] >= 0)
        addD(Dm.data(), M, row + r, cR[sl], v);
      else {
        addD(Dm.data(), M, row + r, 3, V[7] * v);
        addD(Dm.data(), M, row + r, 7, V[3] * v);
      }
    }
  }
  addD(Dm.data(), M, row + 4, 7, -finR[GMAP[4]].v);
  addD(Dm.data(), M, row + 5, 7, finR[GMAP[5]].v);
  // K equation
  J zz[4];
  for (int i = 0; i < 4; i++) {
    zz[i] = jc(V[i]);
    zz[i].d[i] = mkI(1);
  }
  J K = kjet(zz[0], zz[1], zz[2], zz[3]);
  F[row + 6] = K.v - mkI2(Klo, Khi);
  for (int k = 0; k < 4; k++) addD(Dm.data(), M, row + 6, k, K.d[k]);
  int nrows = (flags & 4) ? M - 2 : M - 1;
  for (int r = 0; r < nrows; r++) {
    if (!fin(F[r])) return 300;
    F_lo[r] = F[r].lo;
    F_hi[r] = F[r].hi;
    for (int k = 0; k < M; k++) {
      const I &d = Dm[(size_t)r * M + k];
      if (!fin(d)) return 301;
      D_lo[(size_t)r * M + k] = d.lo;
      D_hi[(size_t)r * M + k] = d.hi;
    }
  }
  return 0;
}

// Generic parametric Krawczyk test.  n = M-1 unknowns (all of V except column jfix).
//   Vc (M): centre; Fc (n): F at the centre and Kc (point evaluation);
//   D (n x M): Jacobian over the box (all of V's box, K box);
//   S = [slo, shi]: interval of the parameter V[jfix]; [Klo,Khi] with centre Kc; K enters only row n-1 (coef -1).
//   C (n x n): preconditioner; Ylo/Yhi (n): unknown box.
//   Output kr (n), q = max row sum of |I - C Dy|.  Returns 1 if kr is inside the interior of Y.
//   Junctions: nj parameter points sj[]; for each, iterate the restricted operator `iters` times
//   (with the same Jacobian) and return the enclosures in jlo/jhi (nj x n).
extern "C" int ms_krawczyk(int M, int jfix, const double *Vc, const double *Fc_lo, const double *Fc_hi,
                           const double *D_lo, const double *D_hi, double slo, double shi, double Kc, double Klo,
                           double Khi, const double *C, const double *Ylo, const double *Yhi, double *kr_lo,
                           double *kr_hi, double *qn, int nj, const double *sj, int iters, double *jlo, double *jhi) {
  int n = M - 1;
  std::vector<int> idx(n);
  int m = 0;
  for (int k = 0; k < M; k++)
    if (k != jfix) idx[m++] = k;
  // A = I - C Dy  (n x n intervals)
  std::vector<I> A((size_t)n * n);
  std::vector<I> Dy((size_t)n * n);
  for (int t = 0; t < n; t++)
    for (int k = 0; k < n; k++) Dy[(size_t)t * n + k] = mkI2(D_lo[(size_t)t * M + idx[k]], D_hi[(size_t)t * M + idx[k]]);
  double q = 0;
  for (int i = 0; i < n; i++) {
    for (int k = 0; k < n; k++) A[(size_t)i * n + k] = mkI(i == k ? 1.0 : 0.0);
    for (int t = 0; t < n; t++) {
      double c = C[(size_t)i * n + t];
      if (c == 0) continue;
      I ci = mkI(c);
      const I *drow = &Dy[(size_t)t * n];
      I *arow = &A[(size_t)i * n];
      for (int k = 0; k < n; k++) {
        const I &d = drow[k];
        if (d.lo == 0 && d.hi == 0) continue;
        arow[k] = arow[k] - ci * d;
      }
    }
    double rs = 0;
    for (int k = 0; k < n; k++) rs = ua(rs, mag(A[(size_t)i * n + k]));
    q = std::max(q, rs);
  }
  *qn = q;
  // CF = C Fc ; CDj = C D[:, jfix] (interval vectors, computed once).  The parameter enters as
  // (C D_j)(s - sc) - C[:, n-1] (K - Kc): grouping C with D_j before multiplying by the symmetric
  // deviation keeps the cancellation inside C D_j (in exact arithmetic C (d (s - sc)) = (C d)(s - sc)).
  std::vector<I> CF(n), CDj(n);
  for (int i = 0; i < n; i++) {
    I a1 = mkI(0), a2 = mkI(0);
    for (int t = 0; t < n; t++) {
      double c = C[(size_t)i * n + t];
      if (c == 0) continue;
      a1 = a1 + mkI(c) * mkI2(Fc_lo[t], Fc_hi[t]);
      a2 = a2 + mkI(c) * mkI2(D_lo[(size_t)t * M + jfix], D_hi[(size_t)t * M + jfix]);
    }
    CF[i] = a1;
    CDj[i] = a2;
  }
  auto image = [&](double s0, double s1, const std::vector<I> &Y, std::vector<I> &out) {
    I sdev = mkI2(s0, s1) - mkI(Vc[jfix]);
    I kdev = mkI2(Klo, Khi) - mkI(Kc);
    std::vector<I> dev(n);
    for (int i = 0; i < n; i++) dev[i] = Y[i] - mkI(Vc[idx[i]]);
    for (int i = 0; i < n; i++) {
      I acc = mkI(Vc[idx[i]]) - CF[i] - CDj[i] * sdev + mkI(C[(size_t)i * n + (n - 1)]) * kdev;
      for (int k = 0; k < n; k++) acc = acc + A[(size_t)i * n + k] * dev[k];
      out[i] = acc;
    }
  };
  std::vector<I> Y(n), out(n);
  for (int i = 0; i < n; i++) Y[i] = mkI2(Ylo[i], Yhi[i]);
  image(slo, shi, Y, out);
  int inside = 1;
  for (int i = 0; i < n; i++) {
    kr_lo[i] = out[i].lo;
    kr_hi[i] = out[i].hi;
    if (!(out[i].lo > Y[i].lo && out[i].hi < Y[i].hi)) inside = 0;
  }
  if (!inside) return 0;
  for (int jj = 0; jj < nj; jj++) {
    std::vector<I> Z = out;
    for (int it = 0; it < iters; it++) {
      std::vector<I> o(n);
      image(sj[jj], sj[jj], Z, o);
      for (int i = 0; i < n; i++) Z[i] = mkI2(std::max(Z[i].lo, o[i].lo), std::min(Z[i].hi, o[i].hi));
    }
    for (int i = 0; i < n; i++) {
      jlo[(size_t)jj * n + i] = Z[i].lo;
      jhi[(size_t)jj * n + i] = Z[i].hi;
    }
  }
  return 1;
}

// Untrusted numerical shot along a given mesh, returning the node states (point values), used to
// build the centre of the multiple-shooting vector.  out: 6 * n values (state at the end of every
// step, (G,G',Q,Q',w,Y)).
extern "C" int ms_nodes(const double *z, int N, int n, const double *steps, double *out) {
  J zj[4];
  for (int i = 0; i < 4; i++) zj[i] = jc(mkI(z[i]));
  J st[6];
  st[0] = zj[0];
  st[1] = zj[1];
  st[2] = jc(mkI(0));
  st[3] = zj[2];
  st[4] = jc(mkI(1));
  st[5] = (recip(mkI(10)) * mkI(-3)) * zj[2];
  int zeros = 0;
  for (int k = 0; k < n; k++) {
    J o[6];
    int stt = one_step(st, zj[3], steps[k], k == 0, N, 0, o, &zeros);
    if (stt) return stt;
    for (int c = 0; c < 6; c++) {
      out[6 * k + c] = 0.5 * (o[c].v.lo + o[c].v.hi);
      st[c] = jc(mkI(out[6 * k + c]));
    }
  }
  return 0;
}

// Diagnostic: tail bounds of one step from a point state, with identity jets (mode 1) or constant
// jets (mode 0).  Not used by the certificates.
extern "C" int step_dbg(const double *st6, double e, double h, int axis, int N, int mode, double *D) {
  static thread_local Ser s;
  J st[6];
  for (int c = 0; c < 6; c++) {
    st[c] = jc(mkI(st6[c]));
    if (mode) st[c].d[c] = mkI(1);
  }
  J ee = jc(mkI(e));
  if (mode) ee.d[6] = mkI(1);
  chart(st, ee, mkI(h), N, axis != 0, s);
  if (!tails(s, ee, h, N, axis != 0, D)) return 10;
  return 0;
}

// Diagnostic: one regular step from a state box with identity jets; out (6 x 8: value + 7 derivatives).
extern "C" int step_box(const double *slo, const double *shi, double elo, double ehi, double h, int axis, int N,
                        double *olo, double *ohi) {
  J st[6];
  for (int c = 0; c < 6; c++) {
    st[c] = jc(mkI2(slo[c], shi[c]));
    if (!axis) st[c].d[c] = mkI(1);
  }
  J ee = jc(mkI2(elo, ehi));
  ee.d[axis ? 3 : 6] = mkI(1);
  J out[6];
  int z = 0;
  int r = one_step(st, ee, h, axis != 0, N, 0, out, &z);
  for (int c = 0; c < 6; c++) {
    olo[c * 8] = out[c].v.lo;
    ohi[c * 8] = out[c].v.hi;
    for (int i = 0; i < 7; i++) {
      olo[c * 8 + 1 + i] = out[c].d[i].lo;
      ohi[c * 8 + 1 + i] = out[c].d[i].hi;
    }
  }
  return r;
}


// Two-parameter chart: the K row is omitted (ms_eval with flags & 4), the columns jf[0], jf[1] of V
// are parameters with intervals [plo[i], phi[i]] and centres Vc[jf[i]].  n = M - 2 unknowns and rows.
// Krawczyk image:  yc - C Fc - sum_i (C D_{jf[i]}) (p_i - pc_i) + (I - C Dy)(Y - yc).
extern "C" int ms_krawczyk2(int M, const int *jf, const double *Vc, const double *Fc_lo, const double *Fc_hi,
                            const double *D_lo, const double *D_hi, const double *plo, const double *phi,
                            const double *C, const double *Ylo, const double *Yhi, double *kr_lo, double *kr_hi,
                            double *qn) {
  int n = M - 2;
  std::vector<int> idx(n);
  int m = 0;
  for (int k = 0; k < M; k++)
    if (k != jf[0] && k != jf[1]) idx[m++] = k;
  // D rows are stored with stride M (rows 0..n-1 used)
  std::vector<I> A((size_t)n * n), CF(n), CD0(n), CD1(n);
  double q = 0;
  for (int i = 0; i < n; i++) {
    I *arow = &A[(size_t)i * n];
    for (int k = 0; k < n; k++) arow[k] = mkI(i == k ? 1.0 : 0.0);
    I a1 = mkI(0), a2 = mkI(0), a3 = mkI(0);
    for (int t = 0; t < n; t++) {
      double c = C[(size_t)i * n + t];
      if (c == 0) continue;
      I ci = mkI(c);
      const double *dl = &D_lo[(size_t)t * M], *dh = &D_hi[(size_t)t * M];
      for (int k = 0; k < n; k++) {
        double lo = dl[idx[k]], hi = dh[idx[k]];
        if (lo == 0 && hi == 0) continue;
        arow[k] = arow[k] - ci * mkI2(lo, hi);
      }
      a1 = a1 + ci * mkI2(Fc_lo[t], Fc_hi[t]);
      a2 = a2 + ci * mkI2(dl[jf[0]], dh[jf[0]]);
      a3 = a3 + ci * mkI2(dl[jf[1]], dh[jf[1]]);
    }
    CF[i] = a1;
    CD0[i] = a2;
    CD1[i] = a3;
    double rs = 0;
    for (int k = 0; k < n; k++) rs = ua(rs, mag(arow[k]));
    q = std::max(q, rs);
  }
  *qn = q;
  I d0 = mkI2(plo[0], phi[0]) - mkI(Vc[jf[0]]);
  I d1 = mkI2(plo[1], phi[1]) - mkI(Vc[jf[1]]);
  std::vector<I> dev(n);
  for (int i = 0; i < n; i++) dev[i] = mkI2(Ylo[i], Yhi[i]) - mkI(Vc[idx[i]]);
  int inside = 1;
  for (int i = 0; i < n; i++) {
    I acc = mkI(Vc[idx[i]]) - CF[i] - CD0[i] * d0 - CD1[i] * d1;
    for (int k = 0; k < n; k++) acc = acc + A[(size_t)i * n + k] * dev[k];
    kr_lo[i] = acc.lo;
    kr_hi[i] = acc.hi;
    if (!(acc.lo > Ylo[i] && acc.hi < Yhi[i])) inside = 0;
  }
  return inside;
}
