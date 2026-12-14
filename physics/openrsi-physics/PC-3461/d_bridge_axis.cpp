// Axis transfer for D_TRANSFER.md. c++ -std=c++17 -O2 -fno-fast-math
// -ffp-contract=off d_bridge_axis.cpp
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
struct D {
  I v, d;
  D(double x = 0) : v(x) {}
  D(I a, I b = 0) : v(a), d(b) {}
  D mid() const { return v.mid(); }
};
D operator+(D a, D b) { return {a.v + b.v, a.d + b.d}; }
D operator-(D a) { return {-a.v, -a.d}; }
D operator-(D a, D b) { return a + (-b); }
D operator*(D a, D b) { return {a.v * b.v, a.d * b.v + a.v * b.d}; }
D operator/(D a, D b) {
  I c = a.v / b.v;
  return {c, (a.d - c * b.d) / b.v};
}
D rt(D a) {
  I c = rt(a.v);
  return {c, a.d / (2 * c)};
}
struct M {
  D a, b, c, d;
  M mid() const { return {a.mid(), b.mid(), c.mid(), d.mid()}; }
  M inv() const {
    D det = a * d - b * c;
    return {d / det, -b / det, -c / det, a / det};
  }
};
M operator*(M p, M q) {
  return {p.a * q.a + p.b * q.c, p.a * q.b + p.b * q.d, p.c * q.a + p.d * q.c,
          p.c * q.b + p.d * q.d};
}
M operator+(M p, M q) { return {p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d}; }
M operator*(D h, M p) { return {h * p.a, h * p.b, h * p.c, h * p.d}; }
struct Mode {
  D Y, W;
};
Mode operator*(M p, Mode x) {
  return {p.a * x.Y + p.b * x.W, p.c * x.Y + p.d * x.W};
}
using Integrals = array<D, 4>;
struct Axis {
  D m, a, dg, mu, lambda;
  Axis(I mm, double width, double l)
      : m(mm), a(3 * m - 1), dg(sym(width)), lambda(sym(l)) {
    // P(g,lambda) from the positive quadratic root.
    D g = 1 - 2 * m + dg, k = 8 * m * m * m * (1 - m) * (1 - m) * (1 - 2 * m);
    D f = lambda / (2 * (1 - g)) - g;
    D P = (rt(f * f + k / (g * (1 - g))) - f) / 2;
    D B = lambda + 2 * (1 - g) * (P - g), r = 2 - 4 * g;
    D Fv = 2 * g * (B + 2 * P * (1 - g)),
      Fg = 2 * (P + g * r) * B + 4 * g * P * ((1 - g) * (r - 1) - (P - g));
    D N = Fg - 3 * a * Fv;
    assert(N.v.lo > 0 && Fv.v.lo > 0);
    mu = -(N * dg + 2 * g * P * lambda) / (a * a * Fv);
    assert(g.v.lo > .098 && g.v.hi < .162 && P.v.lo > .296 && P.v.hi < .342);
    assert((2 * g * P / (a * a * Fv)).v.hi < 10);
    assert((-a * a * Fv / N).v.mag() <= .15);
    mu.d = 1;
    lambda.d = lambda.v * sym(60);
    dg.d = (-(a * a * Fv + 2 * g * P * lambda.d) / N).v;
    assert(mu.v.mag() <= .00015 && dg.d.mag() <= .15);
  }
  struct Data {
    D G, V, Q, R;
  };
  Data solve(D w, const Integrals &H) const {
    D z = 1 - w;
    return {m - a * z + dg * (1 - 3 * w) + a * mu * w + lambda * H[1] / (a * a),
            a * a * (1 + mu) - 3 * a * dg + lambda * H[0] / a,
            w * (z * z + 3 * dg * w * z / a + mu * w * w) +
                6 * lambda * H[3] / (a * a * a),
            z * (3 * z - 2) + 3 * dg * w * (2 - 3 * w) / a + 3 * mu * w * w +
                6 * lambda * H[2] / (a * a * a)};
  }
};
M eye{1, 0, 0, 1};
struct Flow {
  Axis a;
  Integrals H{};
  Mode x{{I(.97, 1), sym(.03)}, {I(-3.56, -3.06), sym(.5)}};
  M B = eye;
  double w = 1. / 128;
  Flow(Axis b) : a(b) {
    D s = 1;
    for (int i = 0; i < 4; i++) {
      s = s * w / (i + 1);
      H[i] = s * D(I(0, 1), sym(.03));
    }
  }
  void step(double h) {
    // Tube for the iterated integrals, narrowed below.
    Mode X = B * x;
    Integrals t = H;
    D v = X.Y;
    for (int i = 0; i < 4; i++) {
      t[i] = H[i] + h * D(sym(4 * v.v.mag() + 1), sym(4 * v.d.mag() + 1));
      v = t[i];
    }
    auto [G, V, Q, R] = a.solve(I(w, w + h), t);
    assert(G.v.lo > 0 && Q.v.lo > 0);
    double ell = sqrt(Q.v.mid() * G.v.mid() / (10 * a.a.v.mid()));
    assert(ell > 0);
    D b = h * G / a.a / ell, c = -10 * D(h) * ell / Q, d = -3 * h * R / Q;
    double L = max(b.v.mag(), (I(c.v.mag()) + d.v.mag()).hi);
    double L1 = max(b.d.mag(), (I(c.d.mag()) + d.d.mag()).hi);
    assert(L < .05);
    I n = max(X.Y.v.mag(), (X.W.v * ell).mag());
    I m = max(X.Y.d.mag(), (X.W.d * ell).mag());
    I y = n / (I(1) - L), dy = (m + L1 * y) / (I(1) - L);
    D u = (b * D(sym(y.hi), sym(dy.hi)));
    v = X.Y + u;
    for (int i = 0; i < 4; i++) {
      D e = h * v;
      D r = H[i] + D(I(0, 1)) * e;
      assert(r.v.lo > t[i].v.lo && r.v.hi < t[i].v.hi &&
             r.d.lo > t[i].d.lo && r.d.hi < t[i].d.hi);
      H[i] = H[i] + e;
      v = r;
    }
    // Peano-Baker series in weighted coordinates, plus a dual tail.
    M L0{0, b, c, d};
    D err{sym((I(L) * L * L / 5).hi), sym((I(L) * L * L1).hi)};
    M T = eye + L0 + .5 * (L0 * L0) + M{err, err, err, err};
    T.b = T.b * ell;
    T.c = T.c / ell;
    M A = T * B;
    M B1 = A.mid();
    double s = B1.a.v.mid(), t1 = B1.b.v.mid(), f = ell * B1.c.v.mid(),
           g = ell * B1.d.v.mid();
    double len = hypot(s, f), len1 = hypot(t1, g);
    if (abs(s * g - t1 * f) < .60 * len * len1) {
      t1 = -f;
      g = s;
      len1 = len;
    }
    B1 = {s / len, t1 / len1, f / len / ell, g / len1 / ell};
    x = (B1.inv() * A) * x;
    B = B1;
    w += h;
  }
  bool check(int steps, bool verbose) {
    while (w < 507. / 512) {
      int e = ilogb(min(w, 1 - w));
      double h = ldexp(1., e - steps);
      assert(w + h <= 507. / 512);
      step(h);
    }
    auto [G, V, Q, R0] = a.solve(w, H);
    auto [Y, W] = B * x;
    D m = a.m, r = a.a, k = rt(r / 2), L0 = 2 - 2 * m, t = rt(Q),
      R = R0 / (2 * t);
    D H0 = t * V / (r * G), B0 = Q * Y / (r * r * G),
      C = (4 * R - H0) * B0 + Q * t * W / (r * r * r);
    D L = 2 - 2 * G + r * (a.lambda * B0 + 2 * R * H0 - H0 * H0);
    D p = ((L + 2) * H0 + r * a.lambda * C) / (k * k * L);
    D phi = 2 * R0 - Q * V / (r * G), coeff = 3 / (r * r * G), D0 = L0 + 2;
    D scale = coeff * 2 * k * t * rt(3 - 4 * m) / D0;
    M mat{coeff * (Q - r * R0 * phi / D0), -coeff * R0 * Q * G / D0,
          scale * phi, scale * Q * G / r};
    auto [X, Z] = (mat * B) * x;
    X.d = X.d + sym(60) * X.v;
    Z.d = Z.d + sym(60) * Z.v;
    I A2 = X.v * X.v + Z.v * Z.v;
    I vol = G.v * G.v * G.v * L.v / (m.v * m.v * m.v * L0.v);
    if (verbose) {
      for (auto d : {G, Q, Y, W, R, p, L, X, Z})
        printf("[%g,%g] d[%g,%g]\n", d.v.lo, d.v.hi, d.d.lo, d.d.hi);
      printf("vol=%g, amp=%g, ratio=%g\n", vol.lo, sqrt(A2.hi * p.v.hi),
             hypot(X.d.mag(), Z.d.mag()) / sqrt(A2.lo) / R.d.lo);
    }
    return R.v.lo > -1.0999 && R.v.hi < -.8001 && R.d.lo > 0 &&
           vol.lo > (1 - r.v / 8 + r.v * r.v / 128).hi &&
           ((L - L0).v).mag() < (r.v / 16).lo && p.v.lo > .0401 &&
           p.v.hi < .1499 &&
           (a.lambda.v * a.lambda.v * A2 * p.v).hi < .9999e-10 &&
           p.d.mag() < (3 * p.v * R.d).lo &&
           (X.d * X.d + Z.d * Z.d).hi <
               ((p.v.lo > .1001 ? 64 : 25) * A2 * R.d * R.d).lo;
  }
};
void cover(I m, double width, double amplitude, int n, int steps) {
  Axis a(m, width, amplitude);
  I u = a.mu.v;
  for (int j = 0; j < n; j++) {
    a.mu.v = u.lo + (I(u.hi) - u.lo) * I(j, j + 1) / n;
    if (!Flow(a).check(steps, false)) {
      fprintf(stderr, "Failure m=[%.12g,%.12g], cell=%d\n", m.lo, m.hi, j);
      Flow(a).check(steps, true);
      abort();
    }
  }
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  for (I m : {I(.4375), I(4) / 9}) {
    cover(m + sym(0x1p-14), 1.501e-6, 4.001e-7, 20, 11);
    printf("PASS 20 cells near m=%.9g\n", m.mid());
  }
  for (int i = 0; i < 128; i++) {
    I m = I(42) / 100 + I(3) * I(i, i + 1) / 12800;
    cover(m, 1.001e-6, 2.501e-7, 12, 10);
  }
  printf("PASS 1536 cells across [0.42,0.45]\n");
}
