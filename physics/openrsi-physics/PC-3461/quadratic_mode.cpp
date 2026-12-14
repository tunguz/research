// Localization in the chart of the reference minimum. See QUADRATIC_MODE.md.
// Interval arithmetic and the oscillator weight adapted from small_mode.cpp.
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
#error Unsafe compiler settings
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && DBL_MANT_DIG == 53 &&
              FLT_EVAL_METHOD == 0);
struct I {
  double l, h;
  I(double x = 0) : l(x), h(x) {}
  I(double lo, double hi) : l(lo), h(hi) { assert(l <= h); }
  double mag() const { return max(abs(l), abs(h)); }
  double mid() const { return .5 * (l + h); }
};
I out(double l, double h) {
  double e = max(abs(l), abs(h)) * 0x1p-48 + 0x1p-240;
  assert(l <= h && e < 1.e50);
  return {l - e, h + e};
}
I operator-(I a) { return {-a.h, -a.l}; }
I operator+(I a, I b) { return out(a.l + b.l, a.h + b.h); }
I operator-(I a, I b) { return a + (-b); }
I operator*(I a, I b) {
  double x = a.l * b.l, y = a.l * b.h, z = a.h * b.l, t = a.h * b.h;
  return out(min({x, y, z, t}), max({x, y, z, t}));
}
I operator/(I a, I b) {
  assert(b.l > 0);
  return a * out(1 / b.h, 1 / b.l);
}
I rt(I x) {
  assert(x.l > 0);
  return out(sqrt(x.l), sqrt(x.h));
}
I sq(I x) {
  double a = x.l * x.l, b = x.h * x.h;
  return out(x.l <= 0 && x.h >= 0 ? 0 : min(a, b), max(a, b));
}
I sym(double x) { return {-x, x}; }
I intersect(I x, I y) { return {max(x.l, y.l), min(x.h, y.h)}; }

// Bounds for each of the four successive antiderivatives of the mode.
using Ints = array<double, 4>;
Ints advance(const Ints &h, double step, double Y) {
  Ints t{};
  for (int j = 0; j < 4; j++) {
    I c = 1, v = h[j];
    for (int i = 1; i <= j; i++) {
      c = c * step / i;
      v = v + c * h[j - i];
    }
    t[j] = (v + c * step * Y / (j + 1)).h;
  }
  return t;
}

// In this file a, m, mu denote r, s and xi in the proof.
// Q and R denote r Q_physical and its derivative in w, respectively.
struct Cut {
  I G, dx, Q, R, dG;
};

struct Axis {
  I a, mu, k, m, g, v, la, L0, b, alpha;
  Axis(I r, I Q, double kk)
      : a(r), mu(Q), k(sym(kk)), m((1 + r) / 3), g((1 - 2 * r) / 3),
        v(sq(r) * (1 + Q)), la(k * sq(r) * r), L0(2 - 2 * m), b(.5, 1),
        alpha(0, 3) {
    g = intersect(g, I(0, .334));
    if (mu.mag() <= .0625)
      alpha = I(0, rt(1 + 19 * I(mu.mag()) + 5 * I(kk) * r).h);
    if (mu.l > 0)
      assert((mu * 4 / 3 - I(kk) * r).l >= 0);
  }
  Cut at(I w, const Ints &B) const {
    I z = 1 - w, s = k * a, dG = a * (-z + mu * w) + s * sym(B[1]);
    I G = intersect(m + dG, g + a * (1 + mu) * w + s * sym(B[1]));
    I dx = v + k * sq(a) * sym(B[0]);
    I Q = w * (sq(z) + mu * sq(w)) + 6 * k * sym(B[3]);
    I R = z * (3 * z - 2) + 3 * mu * sq(w) + 6 * k * sym(B[2]);
    return {G, dx, Q, R, dG};
  }
  // Each positive return value is a violated necessary condition.
  int reject(Cut s, double Y) const {
    auto [G, dx, Q, R, dG] = s;
    if (G.l > 1 || G.h <= 0 || Q.h <= 0)
      return 1;
    if (R.h < 0 && (a * sq(R) - 8 * Q).l > 0)
      return 2;
    if (G.l <= 0)
      return 0;
    I deltaL = -2 * dG + (R * dx + Q / a * (la * sym(Y) - sq(dx) / G)) / G;
    I L = L0 + deltaL;
    I excess = dG * ((sq(G) + m * G + sq(m)) * L0 - 2 * G * sq(G)) +
               sq(G) * (R * dx + Q / a * (la * sym(Y) - sq(dx) / G));
    if ((mu.l > 0 && excess.l > 0) || L.h <= 0)
      return 3;
    if (Q.l <= 0)
      return 0;
    I r = R / 2 * rt(a / (2 * Q)), vv = rt(Q / (2 * a)) * dx / G;
    if (mu.h < 0 && r.h < 0) {
      I U = 1 + (3 - b) * (G - I(.3333, .5)) / (4 * I(.3333, .5)) +
            (1 - b) * (L - I(1, 1.334)) / (4 * I(1, 1.334));
      if ((r + b * vv / 2 + rt(a / 2) * rt(I(alpha.h)) * U).h < 0)
        return 4;
    }
    // Here m bounds the actual upper equilibrium from above.
    if (mu.l > 0 && L.l > 0 && r.h <= 1) {
      I p = ((L + 2) * vv +
             la * Q / a * ((4 * r - vv) * sym(Y) / G + rt(5 / G) * sym(Y))) /
            L;
      if ((p + 1.265625 * excess / (sq(G) * G * L)).l > 0)
        return 5;
    }
    return 0;
  }
};

long counts[7]{}, steps = 0, cells = 0;
struct Flow {
  const Axis &u;
  Ints B{};
  double w = 0, e = 1, b = 0;
  explicit Flow(const Axis &axis) : u(axis) {}
  bool step(double h) {
    assert(h >= 0x1p-25 && (w + h) - w == h && w + h <= 1);
    double Y = 1.08 * sqrt(e / (1 - abs(b)));
    for (int i = 0; i < 32; i++) {
      auto t = advance(B, h, Y);
      auto [G, V, Q, R, dG] = u.at(I(w, w + h), t);
      if (w > 0 && G.l <= 0)
        return false;
      // At the axis use the integral bound on W and a unit norm with zero
      // shear.
      double b1 = 0;
      I boost = 1;
      if (w == 0) {
        if (h > u.a.l / 64 || R.l < .8 || R.h > 1.2)
          return false;
        boost = 2;
      }
      if (w > 0) {
        if (Q.l <= 0)
          return false;
        I freq = rt(10 * G / (u.a * Q)),
          sigma = (V / (u.a * G) - 5 * R / Q) / 2;
        b1 = clamp(sigma.mid() < -2 * freq.mid()
                       ? 2 * freq.mid() / sigma.mid()
                       : sigma.mid() / (2 * freq.mid()),
                   -.68, .8);
        I ds = sigma - 2 * b1 * freq;
        I z = h * (sigma + ds.mag() / rt(1 - sq(b1)));
        if (z.h > .1 || z.h < -.1)
          return false;

        boost = 1 + I(z.h) + .5625 * sq(z.h);
      }
      // Pay the exact norm change before the growth of the new norm.
      I factor = b1 >= b ? (I(1) + b1) / (I(1) + b) : (I(1) - b1) / (I(1) - b);
      double e1 = (e * factor * boost).h;
      double worst = (e * factor * I(max(1., boost.h))).h;
      if ((sq(Y) * (I(1) - abs(b1))).l > worst) {
        e = e1;
        b = b1;
        B = t;
        w += h;
        ++steps;
        return true;
      }
      Y *= 1.125;
    }
    return false;
  }
  bool verify(int precision) {
    while (w < 1) {
      int i = ilogb(max(1 - w, max(.00025, sqrt(u.mu.mag()))));
      double h = ldexp(1., min(ilogb(1 - w), min(i, 0) - precision));
      if (e > 1.e54)
        return false;
      while (!step(h)) {
        h *= .5;
        if (h < 0x1p-25)
          return false;
      }
      Cut c = u.at(w, B);
      double Y = rt(e / (I(1) - abs(b))).h;
      int reason = u.reject(c, Y);
      if (reason) {
        ++counts[reason];
        return true;
      }
      if (Y > 1.e30)
        return false;
    }
    return false;
  }
};

bool cover(double limit, I r, I x, int depth = 0) {
  ++cells;
  Axis a(r, x, (I(limit) / r).h);
  if ((a.g.h < .001 && a.v.h < .01) || a.v.l > 2.75) {
    ++counts[0];
    return true;
  }
  Flow f(a);
  if (f.verify(6) || (depth > 3 && Flow(a).verify(8)))
    return true;
  if (depth >= 16) {
    printf("FAIL r[%g,%g] x[%g,%g] w%g e%.3g B %.3g %.3g %.3g %.3g cells%ld\n",
           r.l, r.h, x.l, x.h, f.w, f.e, f.B[0], f.B[1], f.B[2], f.B[3], cells);
    return false;
  }
  if ((r.h - r.l) / r.h > (x.h - x.l) / x.mag())
    return cover(limit, {r.l, r.mid()}, x, depth + 1) &&
           cover(limit, {r.mid(), r.h}, x, depth + 1);
  return cover(limit, r, {x.l, x.mid()}, depth + 1) &&
         cover(limit, r, {x.mid(), x.h}, depth + 1);
}

void run(int lo, int hi, int j0, double limit) {
  fill(counts, counts + 7, 0L);
  steps = cells = 0;
  for (int i = lo; i <= hi; i++) {
    for (int sign : {-1, 1}) {
      if (i > 0 && sign < 0)
        continue;
      I x = sign * I(ldexp(i == -15 ? 1.375 : 1., i), ldexp(1., i + 1));
      if (i == 0 && sign < 0)
        x = I(-1.00101, -1);
      for (int j = j0; j < -1; j++)
        if (!cover(limit, {ldexp(1., j), ldexp(1., j + 1)}, x))
          exit(1);
    }
  }
  printf("PASS from 2^%d, %ld cells %ld steps, leaves", lo, cells, steps);
  for (int i = 0; i <= 5; ++i)
    printf(" %ld", counts[i]);
  puts("");
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  volatile double half = numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == numeric_limits<double>::min());
  run(-7, 20, -8, .00019);
  run(-15, -8, -6, .00000215);
}
