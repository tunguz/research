// Enclose the shot and its variation using a common angular energy bound.
// Arithmetic from d_next_axis.cpp and canonical conversion from all_mode.py.
// See SCALED_MODE.md for the proof and replay.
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

I powlog(I x) {
  assert(x.mag() < .02);
  I y = x / (2 + x), z = y * y;
  return 2 * y * (1 + z * (I(1) / 3 + z * (I(1) / 5 + z / 7))) + sym(1.e-17);
}
D log1p(D x) { return {powlog(x.v), x.d / (1 + x.v)}; }
D exp1(D x) {
  assert(x.v.mag() < .02);
  I t = 1;
  for (int i = 8; i >= 1; --i)
    t = 1 + x.v * t / i;
  t = t + sym(1.e-18);
  return {t, t * x.d};
}

I sq(I z) { return z.lo < 0 && z.hi > 0 ? I(0, (z * z).hi) : z * z; }
I meet(I z, I f) { return I(max(z.lo, f.lo), min(z.hi, f.hi)); }
using A4 = array<double, 4>;
A4 advance(const A4 &B, double h, double Y) {
  A4 t;
  for (int j = 0; j < 4; j++) {
    I c = 1, v = B[j];
    for (int i = 1; i <= j; i++) {
      c = c * h / i;
      v = v + c * B[j - i];
    }
    t[j] = (v + c * h * Y / (j + 1)).hi;
  }
  return t;
}
struct State {
  D G, V, Q, R, dG;
};
struct Flow {
  D m, a, b, mu, k;
  // E bounds the quadratic form of S. T sqrt(E) bounds the norm of
  // the derivative in the same form. bs is the current shear.
  double w = 0x1p-16, E = 2, T = 200, bs = 0;
  A4 B{}, C{};
  Flow(I mm, double b0, I u, double kk)
      : m(mm), a(3 * m - 1),
        b(sym(b0), I(max(-2., (-8 * (1 - 2 * m.v + a.v * sym(b0))).lo), 0)),
        mu(u, 1), k(kk) {
    B = advance(B, w, 1.2);
    C = advance(C, w, 160);
  }
  State at(I q, const A4 &t, const A4 &v) const {
    D H[4];
    for (int i = 0; i < 4; i++)
      H[i] = k * D(sym(t[i]), sym(v[i]));
    D x = q, z = 1 - x;
    D dG = a * (-z + b * (1 - 3 * x) + mu * x + H[1]);
    D G = m + dG, V = a * a * (1 - 3 * b + mu + H[0]);
    I h = ((1 - 3 * b + mu) * x + H[1]).v;
    G.v = meet(G.v, I(0, 1) + a.v * h);
    D Q = x * (z * z + 3 * b * x * z + mu * x * x) + 6 * H[3];
    D R = z * (3 * z - 2) + 3 * b * x * (2 - 3 * x) + 3 * mu * x * x + 6 * H[2];
    return {G, V, Q, R, dG};
  }
  bool step(double h) {
    double Y = 1.2 * sqrt(E / (1 - bs)), U = Y * T;
    for (int n = 0; n < 6; n++) {
      auto t = advance(B, h, Y), v = advance(C, h, U);
      auto [G, V, Q, R, dG] = at(I(w, w + h), t, v);
      if (G.v.lo <= 0 || Q.v.lo <= 0)
        return false;
      D om = rt(10 * G / (a * Q)), sigma = (V / (a * G) - 5 * R / Q) / 2;
      double b1 = clamp(sigma.v.mid() / (2 * om.v.mid()), 0., .85);
      I den = rt(1 - sq(b1));
      I z = h * (sigma.v + (sigma.v - 2 * b1 * om.v).mag() / den);
      if (z.hi > .1)
        return false;
      I boost = 1;
      if (z.hi > 0)
        boost = 1 + I(z.hi) + .5625 * sq(z.hi);
      I fac = b1 >= bs ? (I(1) + b1) / (I(1) + bs) : (I(1) - b1) / (I(1) - bs);
      double E1 = (E * fac * boost).hi;
      // The additive source from differentiating the oscillator
      // matrix is bounded in the sheared norm by the condition number.
      double T1 = (I(T) + h * rt((I(1) + b1) / (1 - I(b1))) *
                              (I(om.d.mag()) + sigma.d.mag()))
                      .hi;
      if ((sq(Y) * (I(1) - b1)).lo > E1 &&
          (sq(U) * (I(1) - b1)).lo > (E1 * sq(T1)).hi) {
        B = t;
        C = v;
        E = E1;
        T = T1;
        bs = b1;
        assert((w + h) - w == h);
        w += h;
        return true;
      }
      Y *= 1.25;
      U *= 1.5;
    }
    return false;
  }
  bool go(int n) {
    while (w < 1019. / 1024) {
      double h = ldexp(1., ilogb(min(w, 1 - w)) - n);
      while (!step(h)) {
        h *= .5;
        if (h < 0x1p-28)
          return false;
      }
      if (E > 1e40 || T > 1e40)
        return false;
    }
    assert(w == 1019. / 1024);
    return true;
  }
};
struct Counts {
  int radial = 0, direct = 0, energy = 0;
};
bool test(Flow f, Counts &counts) {
  auto [m, a, b, mu, k, w, En, T0, bs, B0, C0] = f;
  // Unconditional polynomial checks on the original axis box, independent
  // of the propagation. These verify its assumed derivative range.
  D g = 1 - 2 * m + a * b, v = a * a * (1 + mu - 3 * b);
  D P = v + 2 * g * (1 - g);
  D B1 = D(sym(k.v.hi)) * a * a * a + 2 * (1 - g) * (P - g), u = 2 - 4 * g;
  D F = 2 * (B1 + 2 * P * (1 - g)),
    N = 2 * (P + g * u) * B1 + 4 * g * P * ((1 - g) * (u - 1) - (P - g)) -
        3 * a * g * F;
  if ((N - .32 * a).v.lo <= 0 || F.v.lo < 1 || F.v.hi > 2.5)
    return false;
  D coeff = (a * a * F + 2 * P * D(sym(100 * k.v.hi)) * a * a * a) / (a * N);
  D eta = -coeff * g;
  if (eta.v.lo < -2 || coeff.v.lo <= 0 || coeff.v.hi > 8)
    return false;
  f.b.d = meet(eta.v, I(-2, 0));
  auto [G, V, Q, R0, dG] = f.at(w, B0, C0);
  D t = rt(Q), R = R0 / (2 * t), H = t * V / (a * G), L0 = 2 - 2 * m;
  I norm = rt(En / (I(1) - bs));
  D Y = a * a * a * k * D(sym(norm.hi), sym((T0 * norm).hi));
  // The second component and its variation have the same interval
  // bounds as the first. Undo the weight before taking physical derivatives.
  D weightedW = Y;
  D W = weightedW / rt(Q * G / (10 * a));
  D B = Q * Y / (a * a * G), C = (4 * R - H) * B + Q * t * W / (a * a * a);
  D dL = -2 * dG + a * (B + 2 * R * H - H * H), L = L0 + dL;

  // Canonical coordinates and the derivative in the new cone.
  D U = (3 * log1p(dG / m) + log1p(dL / L0)) / a;
  D alpha = 3 * m / (4 - 2 * m), beta = alpha * alpha / 6 + .125,
    rho = .5 - alpha / 3;
  D E = log1p(dG / m) / a - rho * U, h = exp1(a * (beta * U - alpha * E)),
    root = rt(a);
  D p = ((L + 2) * H + a * C) / (a * L);
  D e1 = H - rho * a * p;
  D Z = h * e1 / root, Rc = h * (R + alpha * e1 - beta * a * p), pc = h * p;
  D X = U + .75 * a * E * E, Bc = Z + .5 * root * Rc * E,
    Yc = pc + 1.5 * root * E * Bc;
  D M0 = -U, fc = rt(1 - m * (1 - m) * M0 / (2 - m)),
    Lc = (1.5 * fc * fc - .5) / fc;
  // Global lower bound in the canonical gauge.
  I lower = -1 / (1 + m.v * (1 - m.v) * M0.v / (2 - m.v));
  if (Rc.v.hi < lower.lo) {
    ++counts.radial;
    return true;
  }
  Rc.v.lo = max(Rc.v.lo, lower.lo);
  I D1 = Yc.d + Lc.v * X.d, T = Yc.v * Rc.d;
  I A = I(112) / 100 - I(4) / 10 * (rt(M0.v) + 1 + Rc.v);
  I n2 = M0.v * ((6 - 8 * m.v) * E.d * E.d + Bc.d * Bc.d);

  // A second enclosure of A*D1-T from the differentiated energy.
  D dJ = (2 - 4 * m) * (exp1(-a * U - log1p(dL / L0)) - 1);
  I pot = 6 * dG.v + dL.v + dJ.v;
  I Fr = sq(h.v) * (1 + (6 * rho.v * dG.v + (1 - 3 * rho.v) * dL.v +
                         (3 * rho.v - 2) * dJ.v + 2 * beta.v * pot) /
                            (2 * a.v));
  I De = sq(h.v) * (6 * dG.v - 3 * dL.v + 3 * dJ.v - 2 * alpha.v * pot) /
         (2 * a.v);
  I ang = (1.5 * root * E * Bc).v;
  I tL = Lc.v / Fr;
  I gap = ((tL - 1) * pc.v - ang) * Rc.d + (1 + tL * Rc.v) * pc.d +
          (1.5 * root * E * Bc).d + Lc.v * 1.5 * a.v * E.v * E.d -
          tL * (De * E.d + 3 * Z.v * Z.d);
  I scaled = (A - 1) * T + A * gap;
  bool pass = M0.v.hi < .03999 && pc.v.hi < .04999 && E.v.mag() < .25 &&
              Rc.v.hi < 1.0299 && D1.lo > 0 &&
              X.d.mag() < (I(8) / 10 * D1).lo &&
              (T.mag() < (A * D1).lo || (T.lo > 0 && scaled.lo > 0)) &&
              n2.hi < (.25 * D1 * D1).lo;

  if (pass) {
    if (T.mag() < (A * D1).lo)
      ++counts.direct;
    else
      ++counts.energy;
  }
  return pass;
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  volatile double half = numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == numeric_limits<double>::min());
  int flows = 0;
  Counts counts{};
  constexpr int bins = 4;
  for (int n = 0; n < bins; n++)
    for (int j = 44028; j < 65536;) {
      int end = min(
          j + max(1, int(min(3 * j - 131072, (65536 - j) * 3) * .003)), 65536);
      Flow f(I(j / 131072., end / 131072.), 3e-5,
             I(-1. + 2. * n / bins, -1. + 2. * (n + 1) / bins) * 4e-6, 1.01e-6);
      if (!f.go(8) || !test(f, counts)) {
        printf("FAIL j=%d n=%d w=%.17g\n", j, n, f.w);
        return 1;
      }
      j = end;
      ++flows;
    }
  assert(flows == counts.radial + counts.direct + counts.energy);
  printf("PASS %d boxes at w=1019/1024, radial exclusions %d, "
         "direct tests %d, energy tests %d\n",
         flows, counts.radial, counts.direct, counts.energy);
}
