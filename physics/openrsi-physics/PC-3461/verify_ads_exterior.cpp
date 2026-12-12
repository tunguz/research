// PC-3461. Short scalar transfer for the stable-cap problem.
// Read ADS_EXTERIOR.md before changing the estimates.
// Build with the strict floating-point flags in ADS_EXTERIOR.md.

#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <limits>
#ifdef __FAST_MATH__
#error Unsafe fast arithmetic
#endif
#ifdef NDEBUG
#error Assertions are required
#endif
static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53);
using std::abs;
using std::max;
static_assert(FLT_EVAL_METHOD == 0);
static_assert(sizeof(long) >= 8);
constexpr double tiny = 0x1p-900;
struct Bad {};
inline double up(double x) {
  if (!(x >= 0 && x < 1e100))
    throw Bad{};
  return x * (1. + 0x1p-47) + tiny;
}
inline double wide(double x) {
  if (!(x >= 0 && x < 1e100))
    throw Bad{};
  return x * (1. + 0x1p-38) + tiny;
}
inline double roundbound(double x) { return x * 0x1p-51 + tiny; }
struct I {
  double x, r;
  I() : x(0), r(0) {}
  I(double a) : x(a), r(0) {}
  I(double a, double b) : x(a), r(b) { assert(r >= 0); }

  double mag() const { return up(abs(x) + r); }
  double lo() const { return x - up(r + roundbound(abs(x))); }
  double hi() const { return x + up(r + roundbound(abs(x))); }
};
I operator+(I a, I b) {
  double x = a.x + b.x;
  return {x, up(a.r + b.r + roundbound(abs(x)))};
}
I operator-(I a) { return {-a.x, a.r}; }
I operator-(I a, I b) { return a + (-b); }
I operator*(I a, I b) {
  double x = a.x * b.x;
  return {x, up(abs(a.x) * b.r + a.r * b.mag() + roundbound(abs(x)))};
}
I inv(I a) {
  double d = abs(a.x) - a.r;
  if (!(d > tiny))
    throw Bad{};
  double x = 1. / a.x;
  return {x, up(abs(x) * (a.r / d + 0x1p-51))};
}
I operator/(I a, I b) { return a * inv(b); }
I root(I a) {
  if (!(a.x - a.r > tiny))
    throw Bad{};
  double x = std::sqrt(a.x);
  return {x, up(a.r / (x + std::sqrt(a.x - a.r)) + roundbound(x))};
}
I sq(I a) { return a * a; }

struct Data {
  I R, V, L, N, G;
};
// The regular scalar solution at x=1/4. Y,W use initial Y=1,
// factoring out the signed second derivative la at x=0.
Data scalar(I g0, I P, I D0) {
  using D = I;
  constexpr double x = .25;
  constexpr int N = 16;
  D g[N + 3], Q[N + 4], W[N + 1], Y[N + 1];
  g[0] = g0;
  g[1] = x * (P - 2 * g0 * (1 - g0));
  D la = D0 - 2 * (1 - g0) * (P - g0);
  Y[0] = 1.;
  Q[0] = 1.;
  Q[1] = x * (3 * g0 - 1.);
  for (int n = 0; n <= N; n++) {
    if (n > 0) {
      D v{};
      for (int j = 0; j < n; j++)
        v = v + g[j] * W[n - 1 - j];
      Y[n] = (x * v) / n;
    }
    g[n + 2] = (x * x * la * Y[n]) / ((n + 1) * (n + 2));
    Q[n + 2] = (6 * x * g[n + 1]) / ((n + 2) * (n + 3));
    D v = -10 * Y[n];
    for (int j = 1; j <= n; j++)
      v = v - (n + 3 + 2 * j) * Q[j] * W[n - j];
    W[n] = v / (n + 3);
  }
  Q[N + 3] = (6 * x * g[N + 2]) / ((N + 3) * (N + 4));
  D gs{}, ds{}, qs{}, rs{};
  for (int j = 0; j <= N + 2; j++) {
    gs = gs + g[j];
    ds = ds + j * g[j];
  }
  for (int j = 0; j <= N + 3; j++) {
    qs = qs + Q[j];
    rs = rs + (j + 1) * Q[j];
  }
  auto wt = [](const D &v) { return v.mag(); };
  // Absolute tail sums as in the face certificate.
  double Qsum = 0, Gsum = 0, Wsum = 0, Rem1 = 0, Rem2 = 0;
  for (int j = 0; j <= N + 2; j++)
    Gsum += wt(g[j]);
  for (int j = 1; j <= N + 3; j++)
    Qsum += wt(Q[j]) * (1. + 2. * j / (N + 4));
  for (int j = 0; j <= N; j++) {
    Wsum += wt(W[N - j]);
    Rem1 += wt(g[j]) * Wsum;
    int k = j + 1;
    Rem2 += wt(Q[k]) * (1. + 2. * k / (N + 4)) * Wsum;
  }
  for (int j = N + 1; j <= N + 2; j++)
    Rem1 += wt(g[j]) * Wsum;
  for (int j = N + 2; j <= N + 3; j++)
    Rem2 += wt(Q[j]) * (1. + 2. * j / (N + 4)) * Wsum;
  if (!(Qsum < .96))
    throw Bad{};
  double wtW = wide((Rem2 + 10 * x * Rem1 / (N + 1) / (N + 4)) / (1. - Qsum) * 2);
  double gt, qt, yt;
  for (int it = 0;; it++) {
    yt = wide(x * (Rem1 + Gsum * wtW) / (N + 1) * 1.2);
    gt = wide(yt * wt(la) * x * x / ((N + 2) * (N + 3)));
    qt = wide(6 * x * gt / ((N + 4) * (N + 5)));
    double yt1 = wide(x * (Rem1 + Gsum * wtW + gt * (Wsum + wtW)) / (N + 1));
    double wt1 = wide(Rem2 + 10 * yt / (N + 4) + Qsum * wtW + 3 * qt * (Wsum + wtW));
    if (yt >= yt1 && wtW >= wt1)
      break;
    if (it > 10 || !(wtW < 1.e10))
      throw Bad{};
    wtW = wt1 * 1.5;
  }
  gs.r = wide(gs.r + gt);
  ds.r = wide(ds.r + wide(gt * (N + 3)));
  qs.r = wide(qs.r + qt);
  rs.r = wide(rs.r + wide(qt * (N + 5)));
  D ys{}, ws{};
  for (int i = 0; i <= N; i++) {
    ys = ys + Y[i];
    ws = ws + W[i];
  }
  ys.r = wide(ys.r + yt);
  ws.r = wide(ws.r + wtW);
  D sq = root(2 * x * qs), R = rs / (2 * sq), V = sq * ds / (2 * x * gs);
  D U = x * qs * ys / (2 * gs), B = x * qs * sq * ws / 4;
  D T = 2 * (B + (4 * R - V) * U);
  D L = 2 - 2 * gs + 2 * la * U + 4 * R * V - 2 * V * V;
  D Nv = la * T - 2 * (L - 1) * V;
  return Data{R, V, L, Nv, gs};
}

I log1p(I a) {
  if (a.mag() > .125)
    throw Bad{};
  I p = 1;
  for (int i = 12; i >= 2; i--)
    p = 1 - a * p * (i - 1) / i;
  return a * p + I(0, 0x1p-41);
}
struct Ex {
  long cells = 0, pass = 0, germ = 0, bad = 0, jet = 0;
  int depth = 0;
  bool test(I g, I P, I h) {
    I m = (1 + h) / 3, L0 = 2 * (1 - m), a = 3 * m / (4 - 2 * m), b = .125 + a * a / 6,
      rho = .5 - a / 3;
    I A0 = m * m * m * L0;
    I epsi = h * h * (15 + h * (7 + h * (-9 + h * (-3 + 2 * h)))) / 4;
    I dg = 16 * (1 - epsi) / (729 * g * P);
    I la = dg - 2 * (1 - g) * (P - g), v = P - 2 * g * (1 - g);
    I A = g * g * P / A0 - 1;
    if (A.lo() > 0 || (g / 2 + 3 * P / 16 + dg / 48).lo() > 1) {
      jet++;
      return true;
    }
    // Coarse tests use the regular scalar estimate up to x=1/4.
    {
      I z = g + .25 * v + I(.0261, .0053) * la - I(1) / 3;
      I w = v + I(.184, .067) * la;
      if (z.lo() > .004 || z.hi() < -.004 || w.lo() > .045 || w.hi() < -.045) {
        jet++;
        return true;
      }
    }
    // Direct acceptance only inside the domain of ADS_INNER.
    if (A.mag() < .02) {
      I u = log1p(A);
      if (-u.lo() < .00872) {
        I H = P / (m * L0) - 1;
        if (H.mag() < .03 && (-.5 * log1p(H) + a * u / 3).mag() < .00888) {
          pass++;
          return true;
        }
      }
    }
    if (max(g.r, P.r) > .05)
      return false;
    germ++;
    auto s = scalar(g, P, dg);
    I G = s.G, L = s.L;
    I t = G * G * G * L / A0 - 1;
    if (t.hi() < -.00774 || t.lo() > 0)
      return true;
    I u = log1p(t);
    if (u.hi() < -.00774)
      return true;
    I e = -.5 * log1p(G * L / (m * L0) - 1) + a * u / 3;
    if (e.lo() > .0075 || e.hi() < -.0075)
      return true;
    // Convert from the auxiliary time sqrt(2) s to s.
    I V = root(I(2)) * s.V, R = root(I(2)) * s.R;
    I p = 3 * V + root(I(2)) * s.N / L;
    if (p.lo() > .00019 || p.hi() < 0)
      return true;
    I es = V - rho * p, r = R + a * es - b * p;
    I alpha = 3 * G - 1, beta = 9 * G * L / 4 - 1;
    I D = (6 * sq(alpha) * sq(1 + beta) + 6 * sq(beta) + 4 * beta * sq(beta) - 2 * epsi) /
          (3 * (1 + alpha) * sq(1 + beta));
    if ((D + 3 * sq(es + .5 * r * e) + .75 * sq(r * e) - .000241 * r).lo() > 0)
      return true;
    return false;
  }
  bool run(I g, I P, I h, int lev = 0) {
    cells++;
    depth = max(depth, lev);
    try {
      if (g.lo() > 0 && P.lo() > 0 && test(g, P, h))
        return true;
    } catch (Bad &) {
      bad++;
    }
    if (lev > 60 || cells > 2000000) {
      printf("FAIL g %.15g ± %.2g P %.15g ±%.2g h %.15g ± %.2g\n", g.x, g.r, P.x, P.r, h.x,
             h.r);
      return false;
    }
    I *a = g.lo() <= 0                      ? &g
           : P.lo() <= 0                    ? &P
           : 2 * g.r >= max(P.r, h.r * 1.5) ? &g
           : P.r >= 1.5 * h.r               ? &P
                                            : &h;
    a->r *= .5;
    double x = a->x;
    for (int s : {-1, 1}) {
      a->x = x + s * a->r;
      assert(a->x - x == s * a->r);
      if (!run(g, P, h, lev + 1))
        return false;
    }
    return true;
  }
};
int main() {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0. && half + half == std::numeric_limits<double>::min());
  Ex u;
  bool ok = u.run(I(.375, .25), I(.62890625, .625), I(14641. / 33554432, 14641. / 33554432));
  if (!ok)
    return 1;
  printf("PASS exterior exclusion, %ld cells, %ld accepted inside, %ld scalar trials\n",
         u.cells, u.pass, u.germ);
  return 0;
}
