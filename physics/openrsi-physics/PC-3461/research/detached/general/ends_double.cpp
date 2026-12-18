// Finite cap at the singular C endpoint. See ends_double.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <limits>
#include <stdexcept>
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error Strict floating point and assertions required
#endif
using namespace std;
double tup(double x) {
  if (!(x >= 0 && x < 1e100))
    throw runtime_error("bound");
  return x * (1 + 1e-12) + 1e-290;
}
constexpr int D = 4, N = 26;
struct F {
  double a, b;
  F(double x = 0, double y = 0) : a(x), b(y) {}
  friend F operator-(F x) { return {-x.a, -x.b}; }
  static F sum(double x, double y) {
    double s = x + y, t = s - x;
    return {s, (x - (s - t)) + (y - t)};
  }
  friend F operator+(F x, F y) {
    F z = sum(x.a, y.a);
    return sum(z.a, (z.b + x.b) + y.b);
  }
  friend F operator*(F x, F y) {
    double c = x.a * y.a;
    return sum(c, (fma(x.a, y.a, -c) + x.a * y.b) + x.b * y.a);
  }
  friend double abs(F x) { return abs(x.a) + abs(x.b); }
};
struct B {
  F a[D + 1][D + 1]{};
  double e = 0;
  B(double z = 0) { a[0][0] = z; }
  double span(int k = 0) const {
    double r = e;
    for (int i = 0; i <= D; i++)
      for (int j = 0; j <= D - i; j++)
        if (i + j >= k)
          r += abs(a[i][j]);
    return r;
  }
  B operator-() const {
    B c = *this;
    for (auto &r : c.a)
      for (F &x : r)
        x = -x;
    return c;
  }
  friend B operator+(B x, const B &y) {
    double e = x.e, s = x.span() + y.span();
    x.e = 0;
    for (int i = 0; i <= D; i++)
      for (int j = 0; j <= D - i; j++)
        x.a[i][j] = x.a[i][j] + y.a[i][j];
    x.e = tup(e + 0x1p-98 * s + y.e);
    return x;
  }
  friend B operator-(B x, const B &y) { return x + (-y); }
  friend B operator*(const B &x, const B &y) {
    B z;
    for (int i = 0; i <= D; i++)
      for (int j = 0; j <= D - i; j++)
        for (int u = 0; u <= D; u++)
          for (int v = 0; v <= D - u; v++) {
            F p = x.a[i][j] * y.a[u][v];
            if (i + j + u + v <= D)
              z.a[i + u][j + v] = z.a[i + u][j + v] + p;
            else
              z.e += abs(p);
          }
    z.e = tup(z.e + x.e * y.span() + y.e * x.span() +
              0x1p-93 * x.span() * y.span());
    return z;
  }
  friend B operator/(const B &x, const B &y) {
    double c = y.a[0][0].a, d = abs(c) * (1 - 1e-12) - tup(y.span(1));
    if (!(d > 0))
      throw runtime_error("inverse");
    B z(1 / c);
    for (int k = 0; k < 3; k++) {
      z = z * (2 - y * z);
      z.e = 0;
    }
    z.e = tup((1 - y * z).span() / d);
    return x * z;
  }
  friend B tsqrt(const B &x) {
    B z(sqrt(x.a[0][0].a));
    for (int k = 0; k < 3; k++) {
      z = (z + x / z) * .5;
      z.e = 0;
    }
    if (!(x.a[0][0].a * (1 - 1e-12) > tup(x.span(1)) &&
          z.a[0][0].a * (1 - 1e-12) > tup(z.span(1))))
      throw runtime_error("sqrt");
    z.e =
        tup((x - z * z).span() / (z.a[0][0].a * (1 - 1e-12) - tup(z.span(1))));
    return z;
  }
  friend double tnorm(const B &x) { return tup(x.span()); }
  friend void tinflate(B &x, double v) { x.e = tup(x.e + v); }
};
#include "tilt_cap.hpp"

using State = array<B, 4>;
State flow(State y, double h, B &integral) {
  State a[N + 1];
  a[0] = y;
  for (int n = 0; n < N; n++) {
    B d = B(h) / (n + 1), RR, RP, Z, XH, RH;
    for (int j = 0; j <= n; j++) {
      auto &[r, p, x, b] = a[j];
      auto &[v, w, c, g] = a[n - j];
      RR = RR + r * v;
      RP = RP + r * w;
      Z = Z + (p * w + (p + b) * g);
      XH = XH + x * g;
      RH = RH + r * g;
    }
    auto &[r, p, x, b] = a[n];
    a[n + 1] = {d * (B(n == 0 ? .25 : 0) - x * .25 - RR + RP - Z / 6),
                d * (RP - Z / 3), d * (b + XH), -d * (x + RH)};
    for (int j = 0; j < 4; j++)
      y[j] = y[j] + a[n + 1][j];
    integral = integral + r * d;
  }
  double c[N + 1]{}, s = 0, l = 0, f = 0;
  for (int i = 0; i <= N; i++) {
    for (auto &u : a[i])
      c[i] = max(c[i], tnorm(u));
    s += c[i];
  }
  for (int i = 0; i <= N; i++) {
    f += c[N - i];
    l += f * c[i];
  }
  double b = h / (N + 1), e = tup(2 * b * (c[N] + 2.5 * l));
  if (!(b * (c[N] + 2.5 * l + e * (1 + 5 * s + 2.5 * e)) < e * .999))
    throw runtime_error("time tail");
  for (auto &u : y)
    tinflate(u, e);
  tinflate(integral, tup(b * (c[N] + e)));
  return y;
}

// Upper bound the norm of the difference from a decimal affine polynomial.
// Absolute slack covers decimal conversion and binary comparison here.
void verify(B y, double c, double d, double v, double b) {
  B target(c);
  target.a[1][0] = d;
  target.a[0][1] = v;
  assert(tnorm(y - target) + 1e-15 < b);
}
int main() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiny = numeric_limits<double>::min();
  assert(tiny * .5 > 0);
  B d, v;
  d.a[1][0] = 0x1p-19;
  v.a[0][1] = 0x1p-36;
  auto [R, p, L, H, Q] = capjet(1, B(.25) - d / 6 + v, 1 + d);

  State y{R, p, L - 1, H};
  B integ;
  for (int j = 1; j <= 20 * 8 + 3; j++)
    y = flow(y, j <= 4 ? 1. / 32 : 1. / 8, integ);
  verify(Q, .10986328125, 0, 0, 6e-10);
  verify(y[0], -.49994552, 0, .001226, 4.7e-5);
  verify(y[1], .00016344, 0, 2e-7, 8e-9);
  verify(y[2], 0, 2.9642e-5, 0, 1.1e-8);
  verify(y[3], 0, -5.8333e-5, 0, 3.4e-8);
  verify(integ, -7.67380734, 0, .001226, 5.1e-5);
  puts("PASS C cap at time 20, t = 1 + 2^-19 d, |d|, |v| <= 1.");
}
