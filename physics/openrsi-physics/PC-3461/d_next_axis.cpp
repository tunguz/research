// Larger mode transfer at D. See D_NEXT_AXIS.md for assumptions and replay.
// Adapted from d_enlarged_axis.cpp with a fourth order Taylor remainder.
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
struct Mode {
  D Y, W;
};
Mode operator*(M p, Mode x) {
  return {p.a * x.Y + p.b * x.W, p.c * x.Y + p.d * x.W};
}
using Integrals = array<D, 4>;
struct Axis {
  D m, a, dg, mu, lambda, nu, dmu, dl;
  double beta;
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
    // For fixed m, apply the mean value theorem once on the segment
    // from (dg,lambda)=(0,0).  Both coefficients apply at a common point.
    dmu = -a * a * Fv / N;
    beta = 4.18 - 95 * (mm.mid() - .4375);
    dl = (beta * a * a * Fv - 2 * g * P) / N;
    nu = (-N * dg + (beta * a * a * Fv - 2 * g * P) * lambda) / (a * a * Fv);
    mu.d = 1;
    lambda.d = lambda.v * sym(60);
    dg.d = (-(a * a * Fv + 2 * g * P * lambda.d) / N).v;
    assert(mu.v.mag() <= .002 && dg.d.mag() <= .15);
  }
  struct Data {
    D G, V, Q, R;
  };
  Data solve(D w, const Integrals &H) const {
    D z = 1 - w;
    // Separate the leading fourth integral at the double end.
    D N = nu;
    N.d = mu.d + beta * lambda.d;
    return {m - a * z + dg * (1 - 3 * w) + a * mu * w + lambda * H[1] / (a * a),
            a * a * (1 + mu) - 3 * a * dg + lambda * H[0] / a,
            w * (z * z + 3 * dg * w * z / a + N * w * w) +
                lambda * (6 * H[3] / (a * a * a) - beta * w * w * w),
            z * (3 * z - 2) + 3 * dg * w * (2 - 3 * w) / a + 3 * N * w * w +
                lambda * (6 * H[2] / (a * a * a) - D(3) * beta * w * w)};
  }
};
M eye{1, 0, 0, 1};
struct Flow {
  Axis a;
  Integrals H{};
  Mode x{{I(.99858, .99878), sym(.003)}, {I(-3.37, -3.28), sym(.06)}};
  M B = eye;
  double w = 1. / 1024;
  Flow(Axis b) : a(b) {
    a.dg.v = (a.dmu * a.nu + a.dl * a.lambda).v;
    a.mu.v = (a.nu - a.beta * a.lambda).v;
    D s = 1;
    for (int i = 0; i < 4; i++) {
      s = s * w / (i + 1);
      H[i] = s * D(1 - I(1.26, 1.44) * w / (i + 2), sym(.003));
    }
  }
  void step(double h) {
    // Tube for the iterated integrals, narrowed below.
    Mode X = B * x;
    Integrals t = H;
    D v = X.Y;
    for (int i = 0; i < 4; i++) {
      t[i] = H[i] + h * D(sym(5 * v.v.mag() + (i == 0 ? 100 : 1)),
                          sym(5 * v.d.mag() + (i == 0 ? 5000 : 1)));
      v = t[i];
    }
    auto [G, V, Q, R] = a.solve(I(w, w + h), t);
    if (G.v.lo <= 0 || Q.v.lo <= 0)
      throw 1;
    double ell = sqrt(Q.v.mid() * G.v.mid() / (10 * a.a.v.mid()));
    assert(ell > 0);
    D b = h * G / a.a / ell, c = -10 * D(h) * ell / Q, d = -3 * h * R / Q;
    double L = max(b.v.mag(), (I(c.v.mag()) + d.v.mag()).hi);
    double L1 = max(b.d.mag(), (I(c.d.mag()) + d.d.mag()).hi);
    if (L >= .38)
      throw 2;
    I n = max(X.Y.v.mag(), (X.W.v * ell).mag());
    I m = max(X.Y.d.mag(), (X.W.d * ell).mag());
    I y = n / (I(1) - L), dy = (m + L1 * y) / (I(1) - L);
    D u = (b * D(sym(y.hi), sym(dy.hi)));
    v = X.Y + u;
    for (int i = 0; i < 4; i++) {
      D e = h * v;
      D r = H[i] + D(I(0, 1)) * e;
      if (!(r.v.lo > t[i].v.lo && r.v.hi < t[i].v.hi && r.d.lo > t[i].d.lo &&
            r.d.hi < t[i].d.hi))
        throw 3;

      v = r;
    }
    // Taylor coefficients through degree q-1 at the start, order q over
    // the slab as Lagrange remainders, both for the transfer and for Y.
    constexpr int q = 4;
    D err{sym((I(L) / (I(1) - L)).hi),
          sym((I(L1) / ((I(1) - L) * (I(1) - L))).hi)};
    M T = eye;
    D Y[q + 1];
    auto expand = [&](Axis::Data state, M U, int order) {
      D gs[q], rs[q];
      M P[q + 1];
      gs[0] = state.G;
      rs[0] = state.R;
      gs[1] = h * state.V / a.a;
      P[0] = U;
      D scale = h / a.a, gy = scale / ell, rw = -D(h) / state.Q;
      for (int i = 0; i < order; ++i) {
        D A = 0, B0 = 0, C = 10 * D(ell) * P[i].a, E = 10 * D(ell) * P[i].b;
        for (int j = 0; j <= i; ++j) {
          auto F = P[i - j];
          D r = (3 + D(i - j) / (j + 1)) * rs[j];
          A = A + gs[j] * F.c;
          B0 = B0 + gs[j] * F.d;
          C = C + r * F.c;
          E = E + r * F.d;
        }
        D g = gy / (i + 1), r = rw / (i + 1);
        P[i + 1] = {g * A, g * B0, r * C, r * E};
        D yy = P[i].a * X.Y + P[i].b * (ell * X.W);
        if (order < q) {
          Y[i] = yy;
          T = T + P[i + 1];
        }
        if (i + 1 < order)
          rs[i + 1] = scale * (6 * gs[i] - (i == 0 ? 2 : 0)) / (i + 1);
        if (i + 2 < order)
          gs[i + 2] = scale * scale * a.lambda * yy / ((i + 1) * (i + 2));
      }
      Y[order] = P[order].a * X.Y + P[order].b * (ell * X.W);
      if (order == q)
        T = T + P[q];
    };
    expand(a.solve(w, H), eye, q - 1);
    expand({G, V, Q, R}, eye + M{err, err, err, err}, q);
    Integrals H1 = H;
    for (int i = 0; i < 3; ++i) {
      D y = H[i];
      for (int j = i + 1; j < 4; ++j) {
        y = y * h / (j - i);
        H1[j] = H1[j] + y;
      }
    }
    for (int i = 0; i <= q; ++i) {
      D y = Y[i];
      for (int j = 0; j < 4; ++j) {
        y = y * h / (i + j + 1);
        H1[j] = H1[j] + y;
      }
    }
    H = H1;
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
    assert((w + h) - w == h);
    w += h;
  }
  int test() {
    auto [G, V, Q, R0] = a.solve(w, H);
    auto [Y, W] = B * x;
    D m = a.m, r = a.a, k = rt(r / 2), L0 = 2 - 2 * m, t = rt(Q),
      R = R0 / (2 * t);
    D H0 = t * V / (r * G), B0 = Q * Y / (r * r * G),
      C = (4 * R - H0) * B0 + Q * t * W / (r * r * r);
    D L = 2 - 2 * G + r * (a.lambda * B0 + 2 * R * H0 - H0 * H0);
    if (L.v.lo <= 0)
      throw 6;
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
    // Reject on the volume or the radial inequality before trying the cut.
    if (vol.lo > 1 || p.v.hi < 0)
      return 2;
    I pr = vol * G.v * L.v / (m.v * L0.v);
    if (pr.lo > 0) {
      I rate = R.v - (3 * m.v / (2 - m.v)) * (r.v * p.v / 4 - H0.v / 2);
      if (rate.hi < -max(1., (1 / rt(rt(pr))).hi))
        return 3;
    }
    if (R.v.lo > -1.0999 && R.v.hi < -.8001 && R.d.lo > 0 &&
        vol.lo > (1 - r.v / 8 + r.v * r.v / 128).hi &&
        ((L - L0).v).mag() < (r.v / 16).lo && p.v.lo > .10001 &&
        p.v.hi < .1799 && (a.lambda.v * a.lambda.v * A2 * p.v).hi < 2.0249e-5 &&
        p.d.mag() < (3 * p.v * R.d).lo &&
        (X.d * X.d + Z.d * Z.d).hi < (144 * A2 * R.d * R.d).lo)
      return 1;
    return 0;
  }
  int run(int steps) {
    try {
      while (w < 1.0078125) {
        int e = ilogb(min(w, max(1 - w, 1. / 256.)));
        double h = ldexp(1., e - steps);
        step(h);
        if (w >= .875 && fmod(w, 2 * h) == 0) {
          if ((B * x).Y.v.mag() > 1.e7)
            throw 4;
          int code = test();
          if (code > 0)
            return code;
        }
      }
      return 0;
    } catch (int i) {
      return -i;
    }
  }
};
int counters[4]{}, calls = 0;
void solve(Axis a, I n, I l, int dep = 0) {
  if (n.lo > a.nu.v.hi || n.hi < a.nu.v.lo)
    return;
  double h = n.hi - n.lo, r = l.hi - l.lo;
  if (h <= .15 * abs(n.mid()) + 1.e-5) {
    Axis b = a;
    b.nu.v = n;
    b.lambda.v = l;
    b.lambda.d = l * sym(60);
    int bits = h > 7.e-7 ? 5 : h > 1.5e-7 ? 6 : 7;
    Flow f(b);
    int code = f.run(bits);
    ++calls;
    if (code > 0) {
      ++counters[code];
      return;
    }
    if (dep >= 20) {
      fprintf(
          stderr,
          "Failed m=%.9g nu=%.9g ±%.6g l=%.9g ±%.6g dep=%d code=%d w=%.6g\n",
          a.m.v.mid(), n.mid(), h / 2, l.mid(), r / 2, dep, code, f.w);
      exit(1);
    }
  }
  if (r * .11 > h) {
    solve(a, n, I(l.lo, l.mid()), dep + 1);
    solve(a, n, I(l.mid(), l.hi), dep + 1);
  } else {
    solve(a, I(n.lo, n.mid()), l, dep + 1);
    solve(a, I(n.mid(), n.hi), l, dep + 1);
  }
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  for (int j = 0; j < 16; j++) {
    I m(447. / 1024 + j / 8192., 447. / 1024 + (j + 1) / 8192.);
    Axis a(m, 5.001e-5, 2.0001e-4);
    assert(a.nu.v.mag() <= 0x1p-10);
    solve(a, sym(0x1p-10), a.lambda.v);
  }
  printf("PASS %d attempts, %d transfers, %d volume or slope rejections, %d "
         "radial rejections\n",
         calls, counters[1], counters[2], counters[3]);
}
