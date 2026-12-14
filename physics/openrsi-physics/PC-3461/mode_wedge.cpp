// Quantitative wedge estimate for jets close to the double axis. See
// MODE_WEDGE.md. The interval operations and the transfer step follow
// d_bridge_axis.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#ifdef __FAST_MATH__
#error Requires strict binary64 operations
#endif
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && DBL_MANT_DIG == 53 &&
              FLT_EVAL_METHOD == 0);
struct I {
  double lo, hi;
  I(double x = 0) : lo(x), hi(x) {}
  I(double l, double h) : lo(l), hi(h) { assert(l <= h); }
  double mag() const { return max(abs(lo), abs(hi)); }
  double mid() const { return .5 * (lo + hi); }
};
I out(double l, double h) {
  double e = max(abs(l), abs(h)) * 0x1p-50 + 1.e-100;
  assert(e < 1.e30);
  return {l - e, h + e};
}
I operator-(I a) { return {-a.hi, -a.lo}; }
I operator+(I a, I b) { return out(a.lo + b.lo, a.hi + b.hi); }
I operator-(I a, I b) { return a + (-b); }
I operator*(I a, I b) {
  double e = a.lo * b.lo, f = a.lo * b.hi, g = a.hi * b.lo, h = a.hi * b.hi;
  return out(min(min(e, f), min(g, h)), max(max(e, f), max(g, h)));
}
I operator/(I a, I b) {
  assert(b.lo > 0 || b.hi < 0);
  return a * out(1 / b.hi, 1 / b.lo);
}
I rt(I a) {
  assert(a.lo > 0);
  return out(sqrt(a.lo), sqrt(a.hi));
}
I sym(double x) { return {-x, x}; }
struct M {
  I a, b, c, d;
  M mid() const { return {a.mid(), b.mid(), c.mid(), d.mid()}; }
  M inv() const {
    I det = a * d - b * c;
    return {d / det, -b / det, -c / det, a / det};
  }
};
M operator*(M p, M q) {
  return {p.a * q.a + p.b * q.c, p.a * q.b + p.b * q.d, p.c * q.a + p.d * q.c,
          p.c * q.b + p.d * q.d};
}
M operator+(M p, M q) { return {p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d}; }
M operator*(I h, M p) { return {h * p.a, h * p.b, h * p.c, h * p.d}; }
struct Mode {
  I Y, W;
};
Mode operator*(M p, Mode x) {
  return {p.a * x.Y + p.b * x.W, p.c * x.Y + p.d * x.W};
}
using Integrals = array<I, 4>;
I sq(I x) {
  return x.lo >= 0 || x.hi <= 0 ? x * x : I(0, out(0, x.mag() * x.mag()).hi);
}
I meet(I a, I b) { return {max(a.lo, b.lo), min(a.hi, b.hi)}; }
struct Axis {
  I m, a, g0, d, l, v, mu, nu;
  Axis(I mm, I dd, I ll) : m(mm), a(3 * m - 1), g0(1 - 2 * m), d(dd), l(ll) {
    I g = g0 + d, j = g * (1 - g), P0 = (1 - m) * (1 - m),
      K = 8 * m * m * m * P0 * g0;
    I f = l / (2 * (1 - g)) - g, P = (rt(sq(f) + K / j) - f) / 2;
    I slope = -P0 * ((1 - g - g0) * (P0 - g0) - j) / (j * (P + P0 - g));
    I c = (slope - 2 * (1 - g - g0) + 3 * a) / (a * a);
    I s = -P / (2 * (1 - g) * (P + P0 - g) * a * a);
    nu = c * d + (s + 4) * l;
    mu = c * d + s * l;
    v = a * a * (1 + mu) - 3 * a * d;
  }
  struct Cut {
    I G, V, Q, R, dG;
  };
  Cut at(I w, const Integrals &H) const {
    I z = 1 - w, k = l / (a * a);
    I dG = -a * z + d * (1 - 3 * w) + a * mu * w + k * H[1];
    I G = meet(m + dG, g0 + d + v * w / a + k * H[1]);
    I V = v + l * H[0] / a;
    I Q = w * (sq(z) + 3 * d * w * z / a + nu * sq(w)) +
          l * (6 * H[3] / (a * a * a) - 4 * w * sq(w));
    I R = z * (3 * z - 2) + 3 * d * w * (2 - 3 * w) / a + 3 * nu * sq(w) +
          l * (6 * H[2] / (a * a * a) - 12 * sq(w));
    return {G, V, Q, R, dG};
  }
  int reject(Cut c, Mode md) const {
    auto [G, V, Q, R, dG] = c;
    auto [Y, W] = md;
    if (Q.hi <= 0 || G.hi <= 0 || G.lo > 1)
      return 1;
    if (Q.lo <= 0 || G.lo <= 0)
      return 0;
    I B = 3 * m / (2 - m), L0 = 2 - 2 * m;
    I J = R * V + Q / a * (l * Y - V * V / G), l1 = -2 * dG + J / G,
      L = L0 + l1;
    I excess = dG * ((G * G + m * G + m * m) * L0 - 2 * G * G * G) + G * G * J;
    if (excess.lo > 0 || L.hi <= 0)
      return 2;
    I D = rt(Q), R0 = R / (2 * D), u = D * V / (a * G);
    I U = 1 + (3 - B) * dG / (4 * m) + (1 - B) * l1 / (4 * L0);
    if ((R0 + B * u / 2 + U).hi < 0)
      return 3;
    if (L.lo > 0 && R0.hi <= 2) {
      I C = Q / (a * a) * ((4 * R0 - u) * Y / G + D * W / a);
      I p = ((L + 2) * u + a * l * C) / L;
      if (p.hi < 0)
        return 4;
      if ((p * rt(a / 2) + 1.265625 * excess / (G * G * G * L)).lo > 0)
        return 5;
      I vol = G * G * G * L / (m * m * m * L0), pr = vol * G * L / (m * L0);
      if (pr.lo > 0 &&
          (R0 + B * (u - p) / 2).hi < -max(1., (1 / rt(rt(pr))).hi))
        return 6;
    }
    return 0;
  }
};
long steps = 0, cells = 0, passes[8] = {};
struct Flow {
  const Axis &u;
  Integrals H{};
  Mode x{I(.997, 1), I(-3.37, -3.28)};
  M B{1, 0, 0, 1};
  double w = 1. / 1024;
  Flow(const Axis &a) : u(a) {
    I s = 1;
    for (int j = 0; j < 4; ++j) {
      s = s * w / (j + 1);
      H[j] = s * I(.997, 1);
    }
  }
  bool step(double h) {
    auto X = B * x;
    Integrals t = H;
    I v = X.Y;
    for (int j = 0; j < 4; ++j) {
      t[j] = H[j] + h * sym(4 * v.mag() + 1);
      v = t[j];
    }
    auto [G, V, Q, R, dG] = u.at(I(w, w + h), t);
    if (G.lo <= 0 || Q.lo <= 0)
      return false;
    double e = sqrt(Q.mid() * G.mid() / (10 * u.a.mid()));
    I b = I(h) * G / (u.a * e), c = -10 * I(h) * e / Q, d = -3 * I(h) * R / Q;
    double L = max(b.mag(), (I(c.mag()) + d.mag()).hi);
    if (L >= .2)
      return false;
    I n = max(X.Y.mag(), (X.W * e).mag()), y = n / (I(1) - L);
    v = X.Y + b * sym(y.hi);
    Integrals ha{};
    for (int j = 0; j < 4; ++j) {
      I extra = v * h, r = H[j] + I(0, 1) * extra;
      if (!(r.lo > t[j].lo && r.hi < t[j].hi))
        return false;
      ha[j] = H[j] + extra;
      v = r;
    }
    H = ha;
    M L0{0, b, c, d}, Id{1, 0, 0, 1};
    I err = sym((I(L) * L * L / 5).hi);
    M T = Id + L0 + .5 * (L0 * L0) + M{err, err, err, err};
    T.b = T.b * e;
    T.c = T.c / e;
    M A = T * B;
    double s = A.a.mid(), t1 = A.b.mid(), f = e * A.c.mid(), g = e * A.d.mid();
    double len = hypot(s, f), len1 = hypot(t1, g);
    if (abs(s * g - t1 * f) < .6 * len * len1) {
      t1 = -f;
      g = s;
      len1 = len;
    }
    M B1{s / len, t1 / len1, f / len / e, g / len1 / e};
    x = (B1.inv() * A) * x;
    B = B1;
    assert(w + h <= 1 && (w + h) - w == h);
    w += h;
    ++steps;
    return true;
  }
  bool verify(int bits) {
    while (w < 1) {
      double h = ldexp(
          1., min(ilogb(1 - w), ilogb(min(w, max(1 - w, 1. / 256.))) - bits));
      while (!step(h)) {
        h *= .5;
        if (h < 0x1p-28)
          return false;
      }
      if (w >= .5 && fmod(w, 8 * h) == 0) {
        auto X = B * x;
        if (X.Y.mag() > 1.e12 || X.W.mag() > 1.e16)
          return false;
        int n = u.reject(u.at(w, H), X);
        if (n > 0) {
          ++passes[n];
          return true;
        }
      }
    }
    return false;
  }
};
constexpr double width = 4.;
bool cover(I m, I d, I l, int depth = 0) {
  ++cells;
  double lim = (I(d.mag()) * width).hi;
  if (l.lo > lim || l.hi < -lim) {
    ++passes[7];
    return true;
  }
  l = meet(l, sym(lim));
  Axis a(m, d, l);
  assert(a.mu.mag() <= .12);
  Flow f(a);
  if (f.verify(6))
    return true;
  if (depth >= 3 && Flow(a).verify(8))
    return true;
  if (depth >= 6 && Flow(a).verify(10))
    return true;
  if (depth >= 18 || cells > 25000) {
    printf("fail d %.7g ± %.3g l %.7g ± %.3g m %.7g ± %.3g w %.7g nu %.7g ± "
           "%.3g\n",
           d.mid(), (d.hi - d.lo) / 2, l.mid(), (l.hi - l.lo) / 2, m.mid(),
           (m.hi - m.lo) / 2, f.w, a.nu.mid(), (a.nu.hi - a.nu.lo) / 2);
    return false;
  }
  double z = max(d.mag(), .00001);
  double u = 75 * z * (m.hi - m.lo), v = d.hi - d.lo, s = .30 * (l.hi - l.lo);
  I &q = u > max(v, s) ? m : v > s ? d : l;
  double lo = q.lo, hi = q.hi, mid = q.mid();
  q = I(lo, mid);
  if (!cover(m, d, l, depth + 1))
    return false;
  q = I(mid, hi);
  return cover(m, d, l, depth + 1);
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  for (int i = -16; i <= -8; i++) {
    double ds = ldexp(1., i);
    cells = steps = 0;
    for (int s : {1, -1})
      if (!cover(I(447. / 1024, 449. / 1024), s * I(ds, min(2 * ds, .00501)),
                 sym(.001201)))
        return 1;
    printf("PASS %d cells %ld steps %ld\n", i, cells, steps);
    fflush(stdout);
  }
}
