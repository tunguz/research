// PC-3461. Uniform transversality in the inner scaling region.
// See ADS_INNER.md and ADS_CANONICAL.md for the estimates and replay flags.
// Optional single argument sets the thread count, default 8.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <thread>
#include <type_traits>
#include <vector>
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
using std::min;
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
  void check() const {
    if (!(abs(x) < 1.e50 && r >= 0 && r < 1.e50))
      throw Bad{};
  }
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
// Automatic differentiation in up to three initial coordinates.
template <int N> struct AD {
  static_assert(N == 0 || N == 3);
  std::array<I, N + 1> v;
  AD() {}
  AD(double x) { v[0] = x; }
  explicit AD(I x, int i = 0) {
    v[0] = x;
    if (i > 0)
      v[i] = 1.;
  }
  I &operator[](size_t j) { return v[j]; }
  const I &operator[](size_t j) const { return v[j]; }
  friend AD operator-(AD a) {
    for (int i = 0; i <= N; i++)
      a[i] = -a[i];
    return a;
  }
  friend AD operator+(AD a, const AD &b) {
    for (int i = 0; i <= N; i++)
      a[i] = a[i] + b[i];
    return a;
  }
  friend AD operator-(AD a, const AD &b) {
    for (int i = 0; i <= N; i++)
      a[i] = a[i] - b[i];
    return a;
  }
  friend AD operator*(double a, AD b) {
    for (int i = 0; i <= N; i++)
      b[i] = a * b[i];
    return b;
  }
  friend AD operator/(AD b, double a) {
    I c = inv(I(a));
    for (int i = 0; i <= N; i++)
      b[i] = c * b[i];
    return b;
  }
  friend AD operator*(const AD &a, const AD &b) {
    AD r;
    r[0] = a[0] * b[0];
    if constexpr (N > 0) {
      for (int i = 1; i <= 3; i++)
        r[i] = a[i] * b[0] + a[0] * b[i];
    }
    return r;
  }
  friend AD inv(const AD &a) {
    I z = inv(a[0]), d = -(z * z);
    AD c(z);
    if constexpr (N > 0) {
      for (int i = 1; i <= 3; i++)
        c[i] = d * a[i];
    }
    return c;
  }
  friend AD operator/(const AD &a, const AD &b) { return a * inv(b); }
  double wt(double eta) const {
    double a = v[0].mag(), b = 0;
    if constexpr (N > 0) {
      for (int i = 1; i <= 3; i++)
        b += v[i].mag();
    }
    return wide(a + eta * b);
  }
  void grow(double err, double eta) {
    v[0].r = wide(v[0].r + err);
    if constexpr (N > 0) {
      for (int i = 1; i <= 3; i++)
        v[i].r = wide(v[i].r + err / eta);
    }
  }
};

template <class T> using Four = std::array<T, 4>;
template <class T> struct Nine {
  T r, p, u, v, w;
  Four<T> x;
};
template <int N> AD<N> phi2(AD<N> v, AD<N> h) {
  AD<N> a = h * v;
  if (a.wt(.125) > .25)
    throw Bad{};
  AD<N> r = 1.;
  for (int j = 16; j >= 3; j--)
    r = 1. + a * r / j;
  r.grow(0x1p-70, .125);
  return .5 * v * v * r;
}
template <class T> struct Constants {
  T rootd, d, z, h, m, a, b, rho, lambda, omega, delta;
  Four<T> w, c, f;
  Constants(T rootd_, T lambda_)
      : rootd(rootd_), d(rootd * rootd), z(d * d), h(rootd * d), m((1 + lambda_ * z) / 3),
        a(3 * m / (4 - 2 * m)), b(a * a / 6 + .125), rho(.5 - a / 3), lambda(lambda_),
        omega(6 - 8 * m), delta(6 * m * (1 - m) / (2 - m)), w{6 * m, 2 - 2 * m, 2 - 4 * m, -4},
        c{rho + 2 * b, 1 - 3 * rho + 2 * b, 3 * rho - 2 + 2 * b, 2 * b},
        f{1 - 2 * a, -3 - 2 * a, 3 - 2 * a, -2 * a} {}
  T dot(Four<T> x, Four<T> y) const {
    T t = 0.;
    for (int i = 0; i < 4; i++)
      t = t + w[i] * x[i] * y[i];
    return t;
  }
  T pot(T u, T v) const {
    T a = d * (2 * lambda * u + .5 * delta * u * u) + 3 * omega * v * v;
    T b = 0;
    for (int i = 0; i < 4; i++) {
      T t = c[i] * rootd * u + f[i] * v;
      if ((t * h).wt(.125) > .25)
        throw Bad{};
      T r = 1.;
      for (int j = 16; j >= 4; j--)
        r = 1. + t * h * r / j;
      r.grow(0x1p-70, .125);
      b = b + w[i] * t * t * t * r;
    }
    return a + h * b / 6;
  }
};
template <class T> void add9(Nine<T> &x, const Nine<T> &y) {
  x.r = x.r + y.r;
  x.p = x.p + y.p;
  x.u = x.u + y.u;
  x.v = x.v + y.v;
  x.w = x.w + y.w;
  for (int i = 0; i < 4; i++)
    x.x[i] = x.x[i] + y.x[i];
}
// Bilinear coefficients used in the germ recursion and the positive
// Positive majorant for the omitted Taylor coefficients. Every
// component must dominate the tail obtained by substitution.. The latter takes all signs
// positive in the input arrays.
template <class T> struct Parts {
  T rr, rp, ww, rw;
  Four<T> bn;
  void prod(const Nine<T> &b, const Nine<T> &n, const Constants<T> &K) {
    rr = rr + b.r * n.r;
    rp = rp + b.r * n.p;
    ww = ww + b.w * n.w;
    rw = rw + b.r * n.w;
    for (int i = 0; i < 4; i++) {
      T l = K.c[i] * K.rootd * b.u + K.f[i] * b.v + K.h * b.x[i];
      T g = K.c[i] * K.h * n.p + K.f[i] * n.w;
      bn[i] = bn[i] + l * g;
    }
  }
};
template <int N> Nine<double> norm9(const Nine<AD<N>> &x, double eta) {
  Nine<double> a{x.r.wt(eta), x.p.wt(eta), x.u.wt(eta), x.v.wt(eta), x.w.wt(eta), {}};
  for (int i = 0; i < 4; i++)
    a.x[i] = x.x[i].wt(eta);
  return a;
}
template <class T> void visit9(Nine<T> &x, Nine<double> e, auto f) {
  f(x.r, e.r);
  f(x.p, e.p);
  f(x.u, e.u);
  f(x.v, e.v);
  f(x.w, e.w);
  for (int i = 0; i < 4; i++)
    f(x.x[i], e.x[i]);
}
// Analytic regular germ in powers of (s/B)^2. Variables in Nine
// are (r_*, p/s, U, V, W/s, A), with W=sqrt(d) Z.
// Return W at s=B instead of W/s.
template <int N>
Nine<AD<N>> axis(AD<N> rootd, AD<N> mu, AD<N> nu, AD<N> lambda, double B, int n) {
  using T = AD<N>;
  using P = Nine<T>;
  P a[65]{};
  assert(n >= 8 && n <= 64);
  Constants<T> K(rootd, lambda);
  double b = B * B, eta = .015625;
  P &v = a[0];
  v.u = mu;
  v.v = nu;
  for (int j = 0; j < 4; j++) {
    v.x[j] = phi2(K.rootd * K.c[j] * mu + K.f[j] * nu, K.h);
  }
  v.r = (lambda + .5 * K.delta * v.u + .5 * K.d * K.dot(K.c, v.x)) / 3;
  v.p = K.pot(mu, nu) / 2;
  v.w = -(K.omega * nu + K.h * K.dot(K.f, v.x) / 6) / 2;
  P c = a[0];
  for (int i = 1; i <= n; i++) {
    auto &u = a[i];
    u.u = b * K.d * a[i - 1].p / (2 * i);
    u.v = b * a[i - 1].w / (2 * i);
    Parts<T> y{};
    for (int j = 0; j < i; j++)
      y.prod(a[j], a[i - 1 - j], K);
    for (int j = 0; j < 4; j++)
      u.x[j] = b * y.bn[j] / (2 * i);
    u.r = (.5 * K.delta * u.u + .5 * K.d * K.dot(K.c, u.x) - b * K.z * y.rr) / (2 * i + 3);
    u.w = -(K.omega * u.v + K.h * K.dot(K.f, u.x) / 6 + b * K.z * y.rw) / (2 * i + 2);
    u.p = b * (K.z * y.rp - 3 * y.ww) / (2 * i);
    add9(c, u);
  }
  // majorant
  Constants<double> L(0, 0);
  L.rootd = K.rootd.wt(eta);
  L.d = K.d.wt(eta);
  L.h = K.h.wt(eta);
  L.z = K.z.wt(eta);
  L.delta = K.delta.wt(eta);
  L.omega = K.omega.wt(eta);
  for (int i = 0; i < 4; i++) {
    L.c[i] = K.c[i].wt(eta);
    L.f[i] = K.f[i].wt(eta);
    L.w[i] = K.w[i].wt(eta);
  }
  Nine<double> x[65]{}, sum{}, e{};
  Parts<double> y{};
  for (int i = 0; i <= n; i++)
    x[i] = norm9(a[i], eta);
  for (int i = 0; i <= n; i++) {
    add9(sum, x[n - i]);
    y.prod(x[i], sum, L);
  }
  for (int j = 0;; j++) {
    if (j > 12)
      throw Bad{};
    auto q = y;
    q.prod(sum, e, L);
    q.prod(e, sum, L);
    q.prod(e, e, L);
    auto z = x[n];
    add9(z, e);
    Nine<double> t{};
    t.u = b * L.d * z.p / (2 * n + 2);
    t.v = b * z.w / (2 * n + 2);
    t.p = b * (L.z * q.rp + 3 * q.ww) / (2 * n + 2);
    for (int i = 0; i < 4; i++)
      t.x[i] = b * q.bn[i] / (2 * n + 2);
    t.w = (L.omega * t.v + L.h * L.dot(L.f, t.x) / 6 + b * L.z * q.rw) / (2 * n + 4);
    t.r = (.5 * L.delta * t.u + .5 * L.d * L.dot(L.c, t.x) + b * L.z * q.rr) / (2 * n + 5);
    bool ok = true;
    visit9(e, t, [&](double &x, double y) {
      if (x < wide(y)) {
        ok = false;
        x = 2 * wide(y);
      }
    });
    if (ok)
      break;
  }
  visit9(c, e, [&](T &x, double y) { x.grow(y, eta); });
  // Verify the small angular region throughout the inward germ.
  double rad = 0;
  for (int j = 0; j <= n; j++)
    rad += a[j].v[0].mag();
  if (wide((rad + e.v) * K.h[0].mag()) > .05499) {
    for (int i = 0; i < 8; i++) {
      I v(0, e.v), p = 1., t((2 * i + 1) / 16., 1. / 16.);
      for (int j = 0; j <= n; j++) {
        v = v + p * a[j].v[0];
        p = p * t;
      }
      if ((K.h[0] * v).mag() > .05499)
        throw Bad{};
    }
  }
  c.w = B * c.w;

  return c;
}

using T = AD<3>;
// Mode 0 is the full inner box. Modes 1 and 2 replace the fixed
// mu or nu by the free lambda in differentiation. Enclose values
// by the mean value theorem from the parameter midpoint.
struct Input {
  I rootd, mu, nu, lambda;
  int mode = 0;
  Nine<T> data(double B, int n) const {
    int k = (mode == 1 ? 1 : mode == 2 ? 2 : 0);
    T a(rootd, 3), b(mu, k == 1 ? 0 : 1), c(nu, k == 2 ? 0 : 2), e(lambda, k);
    Constants<T> K(a, e);
    auto y = axis(a, b, c, e, B, n);
    using C = AD<0>;
    auto y0 = axis(C(rootd.x), C(mu.x), C(nu.x), C(lambda.x), B, n);
    auto lift = [&](T &t, C r) {
      t[0] = I(r[0].x, up(r[0].r + t[1].mag() * (k == 1 ? lambda.r : mu.r) +
                          t[2].mag() * (k == 2 ? lambda.r : nu.r) + t[3].mag() * rootd.r));
    };
    lift(y.r, y0.r);
    lift(y.u, y0.u);
    lift(y.v, y0.v);
    lift(y.w, y0.w);
    y.p = .5 * B * (K.pot(y.u, y.v) + 3 * y.w * y.w) / (1 + B * B * K.z * y.r);
    return y;
  }
};

struct Drop {};
I hull(double l, double h) {
  if (!(l <= h && abs(l) < 1.e35 && abs(h) < 1.e35))
    throw Bad{};
  double m = (l + h) / 2;
  return {m, up(max(m - l, h - m))};
}
I widen(I a, double x) { return I(a.x, up(a.r + x)); }
I clamp(I a, double l, double h) {
  double x = max(a.lo(), l), y = min(a.hi(), h);
  if (x > y)
    throw Drop{};
  return hull(x, y);
}
I squareI(I a) {
  return hull(max(0., abs(a.x) - a.r) * max(0., abs(a.x) - a.r) * (1. - 0x1p-48),
              up(a.mag() * a.mag()));
}
double sqrtd(double x) { return wide(std::sqrt(max(x, 0.))); }
double hypo(double x, double y) { return sqrtd(x * x + y * y); }
// State X,Y,S=R-1/t and one variation. n bounds the sheared oscillator norm.
struct Slow {
  I x, y, s, dx, dy, ds;
  double n;
  void check() const {
    for (auto &a : {x, y, s, dx, dy, ds})
      a.check();
    if (!(n >= 0 && n < 1.e30))
      throw Bad{};
  }
};
struct Coeff {
  I d, z, m, delta, k;
  double g, h, rootd, Mi, B;
  Coeff(const Input &u, double r)
      : d(squareI(u.rootd)), z(squareI(d)), m((1 + u.lambda * z) / 3),
        delta(6 * m * (1 - m) / (2 - m)), k(u.lambda), g(d.hi()), h(z.hi()),
        rootd(u.rootd.mag()), Mi(min(10., u.mu.mag())), B(r) {}
  Slow start(const Input &u, int which = 1, int n = 18) const {
    auto a = u.data(B, n);
    T v = a.v, w = a.w, r = a.r, t(d * B);
    // U,E=V/sqrt d,Z=W/sqrt d, rhat=1/B+d² B r
    T x = a.u + .75 * T(d) * v * v;
    T z = w + .5 * (T(1.) / B + B * T(this->z) * r) * v;
    T y = a.p + 1.5 * v * z, s = t * r;
    I e = a.w[which] + .5 * (I(1.) / B + B * this->z * a.r[0]) * v[which];
    double b = wide(sqrtd(B) * hypo(1.826 * v[which].mag(), e.mag()));
    return {x[0], y[0], s[0], x[which], y[which], s[which], b};
  }
  I P(I x) const { return (k + delta * x / 4) * x; }
  I F(I x) const { return k + delta * x / 2; }
};
// h is a step in t starting at t = B d + tau. a bounds d/t.
// b1 and b2 bound the integrals of d/t^2 and d^2/t^3.
struct Time {
  I t, dt, weight;
  double hi, lo, a, b1, b2;
  Time(const Coeff &c, double tau, double h = 0.) {
    double d = c.g;
    I ts = c.B * c.d + tau;
    t = ts + I(h / 2, h / 2);
    hi = t.hi();
    lo = max(0., t.lo());
    a = lo > tiny ? min((I(1.) / c.B).hi(), up(d / lo)) : (I(1.) / c.B).hi();
    double gap = ts.lo();
    if (h == 0) {
      b1 = b2 = 0;
      dt = weight = 1;
      return;
    }
    double l = max(gap, 0.), r = ts.hi();
    I p = hull(max(0., (I(l) / (I(l) + h)).lo()), min(1., (I(r) / (I(r) + h)).hi()));
    dt = p * p;
    weight = (1 + p + dt) / 3;
    b1 = wide(l <= tiny ? a : min(a, d * h / (l * (l + h))));
    b2 = wide(.5 * b1 * (a + min(a, d / max(tiny, l + h))));
  }
};
// Bounds for the inhomogeneous terms in the slow differential
// inclusions. The singular terms already include their time integral.
struct Estimate {
  double f2, f, v, m, ce, du, r, r2;
  double ex, ey, es, esing, edx, edy, eds, edsing, L, Lsing, N;
  I rl;
  Estimate(const Coeff &c, const Time &D, const Slow &u) {
    const auto &x = u.x, &y = u.y;
    double a = D.a, g = c.g, z = c.h, d3 = c.rootd * g, sa = sqrtd(a);
    rl = 1 + D.t * u.s;
    r = rl.mag();
    r2 = r * r;
    double h =
        (2 * rl * y - 2 * D.t * c.P(x) + I(wide(.08 * z * D.hi * x.mag() * x.mag() * x.mag())))
            .hi();
    double m0 = c.Mi;
    for (int j = 0; j < 2; j++) {
      double b = (I(h) + I(wide(D.hi * z * z * m0 * m0 * m0 * m0))).hi();
      if (b < 0)
        throw Drop{};
      f2 = wide(b / 8.4);
      f = sqrtd(f2);
      v = sqrtd(b / 3. + a * a * r2 * f2 / 4);
      m0 = min(c.Mi, wide(x.mag() + .75 * g * a * f2));
    }
    m = wide(m0);
    ce = wide(u.n / 1.82);
    du = wide(u.dx.mag() + 1.5 * g * a * f * ce);
    double sgn = u.s.lo(), ds = u.ds.mag();
    ex = wide(.75 * a * a * r * f2);
    ey = wide(.04 * z * x.mag() * x.mag() * x.mag() + .14 * d3 * sa * m * m * f +
              2.9 * c.rootd * sa * a * f2 * f + .04 * g * a * f2);
    es = wide(.12 * z * x.mag() * x.mag() + .55 * d3 * sa * m * f + .7 * g * a * f2);
    esing = wide(.75 * D.b2 * r2 * f2);
    edx = wide(.75 * a * a * (D.hi * f2 * ds + 2 * r * f * ce));
    edy = wide(.12 * z * x.mag() * x.mag() * u.dx.mag() +
               (.275 * d3 * sa * m * f + .14 * g * a * f2) * du +
               (.14 * d3 * sa * m * m + 8.8 * c.rootd * sa * a * f2 + .08 * g * a * f) * ce +
               1.5 * a * a * r * f2 * ds);
    edsing = wide(1.5 * D.b2 * r2 * f * ce);
    eds = wide((.24 * z * m + .55 * d3 * sa * f) * du + .55 * d3 * sa * m * ce +
               1.4 * g * a * f * ce);
    L = wide(max(0., -.5 * sgn) + (1.4 * g * m + 68 * c.rootd * sa * f) / (12 * 1.82) +
             g * (2 + m + .05) / (8 * 1.82));
    Lsing = wide(D.b1 * r2 / (8 * 1.82));
    N = wide(v * ds + (1.1 * g * sqrtd(D.hi) * m + 1.4 * g * f) * du / 6);
  }
};
bool inside(const Slow &a, const Slow &b) {
  auto ok = [](I x, I y) {
    return x.lo() > y.x - y.r * (1. - 0x1p-48) && x.hi() < y.x + y.r * (1. - 0x1p-48);
  };
  return ok(a.x, b.x) && ok(a.y, b.y) && ok(a.s, b.s) && ok(a.dx, b.dx) && ok(a.dy, b.dy) &&
         ok(a.ds, b.ds) && a.n <= b.n;
}
I inflate(I x, I y, double factor = 1.06) {
  return I(x.x, up(max(x.r, (y - I(x.x)).mag()) * factor + 1.e-14));
}
Slow inflate(const Slow &x, const Slow &y) {
  return {inflate(x.x, y.x),
          inflate(x.y, y.y),
          inflate(x.s, y.s),
          inflate(x.dx, y.dx),
          inflate(x.dy, y.dy),
          inflate(x.ds, y.ds),
          up(max(x.n, y.n) * 1.06 + 1.e-13)};
}
// Enclose the complete step before bounding its endpoint.
// The S and dS components use the exact integrating factor t^2.
Slow advance(const Slow &w, const Coeff &c, double t, double h) {
  Time b(c, t, h);
  Slow u = w;
  for (int j = 0; j < 16; j++) {
    Estimate e(c, b, u);
    I X = widen(u.y, e.ex);
    I Y = widen(c.P(u.x), e.ey);
    I S = widen(c.F(u.x) - squareI(u.s), e.es);
    I DX = widen(u.dy, e.edx);
    I DY = widen(c.F(u.x) * u.dx, e.edy);
    I DS = widen(.5 * c.delta * u.dx - 2 * u.s * u.ds, e.eds);
    I factor = hull(b.dt.lo(), 1.);
    I hh = hull(0, h);
    double K = wide(h * e.L + e.Lsing);
    if (K > .65)
      throw Bad{};
    double n = wide((w.n + h * e.N) / (1. - K));
    Slow r{w.x + hh * X,
           w.y + hh * Y + hull(-e.esing, 0),
           factor * w.s + hh * S,
           w.dx + hh * DX,
           w.dy + hh * DY + I(0, e.edsing),
           factor * w.ds + hh * DS,
           n};
    if (inside(r, u)) {
      I xm = w.x + .5 * h * X, ym = w.y + .5 * h * Y + hull(-e.esing, 0),
        dxm = w.dx + .5 * h * DX, dym = w.dy + .5 * h * DY + I(0, e.edsing);
      I ff = c.F(xm);
      double var = wide(.5 * h * h * X.mag() * X.mag());
      Slow a{w.x + h * widen(ym, e.ex),
             w.y + h * widen(c.P(xm), e.ey + var) + hull(-e.esing, 0),
             b.dt * w.s + h * b.weight * S,
             w.dx + h * widen(dym, e.edx),
             w.dy + h * widen(ff * dxm, e.edy + wide(h * h * X.mag() * DX.mag())) +
                 I(0, e.edsing),
             b.dt * w.ds + h * b.weight * DS,
             n};
      a.check();
      return a;
    }
    u = inflate(w, r);
  }
  throw Bad{};
}
// Intersect with necessary bounds on every stable shot. The final
// return tests the negation of (3) in ADS_CANONICAL.md.
bool clip(const Coeff &c, double t, Slow &y, int j = 0) {
  Time b(c, t);
  Estimate e(c, b, y);
  double ss = e.f2;
  y.x = clamp(y.x, -c.Mi, wide(.75 * c.g * b.a * ss));
  y.y = clamp(y.y, -wide(1.5 * b.a * e.f * e.v), y.y.hi());
  if (b.lo > tiny)
    y.s = clamp(y.s, -wide(1 + 1 / b.lo), wide(b.hi / 3));

  if (c.k.x == 1. && c.k.r == 0. && b.lo >= 1.) {
    y.x = clamp(y.x, -c.Mi, 0);
    double l = max(0., -y.x.hi()), r = -y.x.lo();
    if (r < 6.) {
      double s0 = max(0., .975 - up(2 * r / 15)), s1 = 1.025 - 2 * l / 15;
      double a = .99999 * std::sqrt(s0), d = 1.00001 * std::sqrt(s1);
      y.y = clamp(y.y, .99999 * a * l, up(d * r));
      y.x = clamp(y.x, -up(max(0., y.y.hi()) / a), -max(0., y.y.lo()) * .99999 / d);
    }
  }
  if (j == 0)
    return clip(c, t, y, 1);
  if (!(b.lo > .04 && e.m <= 2 && e.f <= 1.49 * std::sqrt(b.lo) &&
        (y.y + I(wide(1.5 * b.a * e.f * e.v))).hi() <= 1.999 &&
        (y.s + I(1.) / b.lo).hi() <= 1.199))
    return false;
  double n = wide(y.n * (1. + b.a * e.r / (2 * 1.82)) / std::sqrt(b.lo));
  I p = y.dy + hull(.99999 - .18 * e.m, 1.01001) * y.dx;
  return c.k.x == 1. && c.k.r == 0. &&
         max(p.lo(), (-p).lo()) >
             wide(c.h * (21 * e.m * (e.du + y.ds.mag()) + 9 * sqrtd(e.m) * n));
}

struct Tester {
  long total = 0, steps = 0, passes = 0, drops = 0, bad = 0, late = 0;
  int md = 0;
  double h = .03125, B = 1.5;
  bool test(Input u, int n = 16) {
    try {
      Coeff c(u, B);
      int which = u.mode ? 0 : abs(u.nu.x) > .55 && u.mu.x > -6.5 ? 2 : 1;
      auto y = c.start(u, which, n);
      if (!which) {
        y.dx = y.dy = y.ds = 0;
        y.n = 0;
      }
      for (int j = 0; h * j < 3.5; j++) {
        steps++;
        if (clip(c, h * j, y)) {
          passes++;
          return true;
        }
        if (y.x.r > 3 || y.y.r > 4) {
          late++;
          return false;
        }
        y = advance(y, c, h * j, h);
      }
      late++;
      return false;
    } catch (Drop &) {
      drops++;
      return true;
    } catch (Bad &) {
      bad++;
      return false;
    }
  }
  bool cover(Input u, int lev = 0) {
    md = max(lev, md);
    total++;
    double d = u.rootd.r * 7., m = u.mu.r * .45, v = u.nu.r * (.5 + 4 * abs(u.nu.x)),
           a = u.lambda.r * (4 - u.mu.x);
    double r = max(max(d, m), max(v, a));
    if (r < .55 && test(u))
      return true;
    if (lev >= 32 || total > 2000000) {
      printf("failed %.12g±%.3g %.12g±%.3g %.12g±%.3g %.12g±%.3g lev %d\n", u.rootd.x,
             u.rootd.r, u.mu.x, u.mu.r, u.nu.x, u.nu.r, u.lambda.x, u.lambda.r, lev);
      return false;
    }
    for (int i : {-1, 1}) {
      Input w = u;
      I &x = d == r ? w.rootd : m == r ? w.mu : v == r ? w.nu : w.lambda;
      double q = x.r * .5;
      assert(q > 0 && x.x + i * q - x.x == i * q);
      x = I(x.x + i * q, q);
      if (!cover(w, lev + 1))
        return false;
    }
    return true;
  }
};

// Only dyadic cells. Every recursive call tests the full input
// box or tests both halves. Failed tests give no accepted leaves.
int main(int argc, char **argv) {
  if (argc > 2)
    return 2;
  int threads = argc == 2 ? std::atoi(argv[1]) : 8;
  if (threads < 1 || threads > 64)
    return 2;
  std::vector<Input> tasks;
  I all(11. / 128, 11. / 128);
  for (int i = 0; i < 11; i++)
    for (int j : {-1, 1}) {
      tasks.push_back({I((2 * i + 1) / 128., 1. / 128), I(-5, 5), I(j * .875, .875), I(1), 0});
    }
  tasks.push_back({all, I(-10), I(0, 1.75), I(.5, .5), 1});
  for (int j : {-1, 1})
    tasks.push_back({all, I(-5, 5), I(j * 1.75), I(.5, .5), 2});
  std::atomic<size_t> next{0};
  std::atomic<bool> ok{true};
  std::atomic<long> steps{0}, passes{0}, drops{0};
  auto work = [&]() {
    assert(std::fegetround() == FE_TONEAREST);
    volatile double half = std::numeric_limits<double>::min() / 2;
    assert(half > 0. && half + half == std::numeric_limits<double>::min());
    while (ok) {
      size_t i = next++;
      if (i >= tasks.size())
        return;
      Tester test;
      if (!test.cover(tasks[i])) {
        ok = false;
        return;
      }
      steps += test.steps;
      passes += test.passes;
      drops += test.drops;
    }
  };
  std::vector<std::thread> pool;
  for (int i = 0; i < threads; i++)
    pool.emplace_back(work);
  for (auto &t : pool)
    t.join();
  if (!ok) {
    puts("FAIL inner transversality");
    return 1;
  }
  printf("PASS inner transversality, %ld tangent tests, %ld exclusions, %ld trial steps\n",
         passes.load(), drops.load(), steps.load());
  return 0;
}
