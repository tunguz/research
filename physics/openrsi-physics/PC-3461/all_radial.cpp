// PC-3461. Integral comparison on a wing from maximum to regular cap.
// See ALL_RADIAL.md. This checker uses only upper sums.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <limits>
#ifdef __FAST_MATH__
#error Strict binary64 required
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
  I(double a, double b) : l(a), h(b) { assert(a <= b); }
};
I out(double a, double b) {
  double pad = max(abs(a), abs(b)) * 0x1p-50 + 1.e-100;
  assert(pad < 1.e20);
  return {a - pad, b + pad};
}
I operator-(I a) { return {-a.h, -a.l}; }
I operator+(I a, I b) { return out(a.l + b.l, a.h + b.h); }
I operator-(I a, I b) { return a + (-b); }
I operator*(I a, I b) {
  double x = a.l * b.l, y = a.l * b.h, z = a.h * b.l, t = a.h * b.h;
  return out(min(min(x, y), min(z, t)), max(max(x, y), max(z, t)));
}
I operator/(I a, I b) {
  assert(b.l > 0);
  return a * out(1 / b.h, 1 / b.l);
}
I rt(I a) {
  assert(a.l > 0);
  return out(sqrt(a.l), sqrt(a.h));
}
I sq(I a) { return a * a; }

constexpr int N = 256, M = 192;
static_assert((N & (N - 1)) == 0);
constexpr double dt = 1. / N;
struct Bin {
  double a, b, q, z, v, f, w;
};
// T<=t. g is the mean of G. When r>0 we assume Q'(0)<=-r.
// Return a bound for |Q_r(T)/T-1|, or an intentionally failing value.
double check(I g, double t, double r = 0) {
  array<Bin, N> boxes;
  I h = sq(t);
  double v = 0, total = 0;
  for (int i = 0; i < N; i++) {
    double a = dt * i, b = a + dt;
    I y(a, b), D = 1 + h * y * (-2 + 3 * sq(1 - g));
    I q = (h / D).h;
    I improved = y + 1 - 6 * g + I(r) / t;
    if (r > 0 && improved.l > 0)
      q = min(q.h, (1 / improved).h);
    I z = (i == N - 1 ? 0. : (q * (I(1) / 3 + (I(2) / 3 - g) / (1 - b))).h);
    auto bound = [&](I v) {
      double result = (sq(v) + 6 * q * v + 12 * sq(q)).h;
      return i == N - 1 ? result
                        : min(result, (sq(v) / 3 + 2 * z * v + 12 * sq(z)).h);
    };
    // The trial height need not be rounded up. Only the acceptance
    // test is used in the proof.
    bool ok = false;
    double u = v + 1.001 * dt * bound(v);
    for (int j = 0; j < 10; j++) {
      double s = (I(v) + dt * I(bound(u))).h;
      if (s < u && u > v) {
        ok = true;
        break;
      }
      u = s + (s - v) * .001;
      if (u > 1.e6)
        break;
    }
    if (!ok)
      return 1.e10;
    v = u;
    double f = (2 * q + v).h;
    if (i < N - 1)
      f = min(f, (2 * z + I(2) * v / 3).h);
    boxes[i] = {a, b, q.h, z.h, v, f, 0};
    // Past bins use their previously proved E bounds. In the current bin
    // absorb the diagonal coefficient into the left hand side.
    double sum = (I(f) * b).h;
    for (int j = 0; j <= i; j++) {
      auto s = boxes[j];
      I gap = I(b) - s.a;
      I rel = j == N - 1 ? I(1) : I((gap / (1 - s.a)).h);
      I A = 3 * I(s.q) * gap * rel;
      I rem = (1 - rel) / (1 + 2 * q * gap);
      double rho = (12 * I(s.q) * rel + 3 * I(s.v) * (1 - rem)).h;
      if (j < N - 1) {
        I other = (14 * (1 - g) - 2 * y - 8 * I(s.a) / 3) * s.q / (1 - s.b) +
                  2 * I(s.v) / 3;
        rho = min(rho, min(other.h, (12 * I(s.z) + s.v).h));
      }
      assert(rho >= 0);
      I kernel = dt * (I(f) * A + rho);
      if (j < i)
        sum = (I(sum) + kernel * s.w).h;
      else {
        if (kernel.h >= 1)
          return 1.e10;
        sum = (I(sum) / (1 - kernel)).h;
      }
    }
    boxes[i].w = sum;
    I w = i == N - 1 ? 1 : min(1., (g / (1 - b)).h);
    total = (I(total) + 3 * dt * q * (1 - a) * w * (2 - w) * sum).h;
  }
  return total;
}
int main() {
  assert(fegetround() == FE_TONEAREST);
  I r = I(21) / 10, p = I(15) / 7, y = I(9) / 16;
  double first = 0, second = 0, third = 0;
  int m1 = 0, m2 = 0, m3 = 0;
  for (int i = 0; i < M; i++) {
    I g = 2 * I(i, i + 1) / (3 * M);
    I delta = 1 - sq(2 - 3 * g) / 2;
    I t = 2 / (r + rt(sq(r) - 4 * delta));
    I u = 2 / (p + rt(sq(p) - 4 * delta));
    auto update = [&](double &best, int &idx, double p) {
      assert(isfinite(p));
      if (best < p) {
        best = p;
        idx = i;
      }
    };
    update(first, m1, check(g, y.h));
    update(second, m2, check(g, u.h, p.l));
    update(third, m3, (I(check(g, t.h, r.l)) / (r / t + 3 - 6 * g)).h);
  }
  printf("bounds %.8f[%d] %.8f[%d] %.8f[%d]\n", first, m1, second, m2, third,
         m3);
  return (first < .5 && second < .875 && third < 121. / 128) ? 0 : 1;
}
