// PC-3461. Interval certificate for all stable J=0 face caps.
// Read TAIL_FACES.md and FACE_DOUBLE.md before changing the estimates.
// Build with the strict floating-point flags in TAIL_FACES.md.
// The optional argument sets the thread count (default 8).

#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <thread>
#include <atomic>
#include <type_traits>
#include <cfloat>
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
using V = std::array<double, 4>;
using M = std::array<V, 4>;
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
I root(I a) {
  if (!(a.x - a.r > tiny))
    throw Bad{};
  double x = std::sqrt(a.x);
  return {x, up(a.r / (x + std::sqrt(a.x - a.r)) + roundbound(x))};
}
I sq(I a) { return a * a; }
using VI = std::array<I, 4>;
using MI = std::array<VI, 4>;
double norm(const V &x) {
  double s = 0;
  for (double u : x)
    s += u * u;
  return std::sqrt(s);
}
double dot(const V &x, const V &y) {
  double s = 0;
  for (int i = 0; i < 4; i++)
    s += x[i] * y[i];
  return s;
}
double maximum(const V &x) { return *std::max_element(x.begin(), x.end()); }
MI invert(const M &m) {
  MI x{};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      x[i][j] = m[j][i];
  MI y{};
  for (int i = 0; i < 4; i++)
    y[i][i] = 1.;
  for (int i = 0; i < 4; i++) {
    int q = i;
    for (int j = i + 1; j < 4; j++)
      if (abs(x[j][i].x) > abs(x[q][i].x))
        q = j;
    std::swap(x[i], x[q]);
    std::swap(y[i], y[q]);
    I a = inv(x[i][i]);
    for (int k = 0; k < 4; k++) {
      x[i][k] = x[i][k] * a;
      y[i][k] = y[i][k] * a;
    }
    for (int j = 0; j < 4; j++)
      if (j != i) {
        a = x[j][i];
        for (int k = 0; k < 4; k++) {
          x[j][k] = x[j][k] - a * x[i][k];
          y[j][k] = y[j][k] - a * y[i][k];
        }
      }
  }
  for (auto &row : y)
    for (auto z : row)
      z.check();
  return y;
}
struct Box {
  V c, r, s;               // radii r and relative tangent s, s[0]=1
  M b;                     // basis columns b[j]
  double k = 1, rel = -1.; // p=k² h, H=k b, L=base+k a
  bool vertex = false, dmode = false;
  int depth = 0;
  double t = 0;
  void check() const {
    if (!(k >= 0x1p-100 && k <= 1 && (!vertex || k == 1) && rel >= -1. && s[0] == 1.))
      throw Bad{};
    for (int i = 0; i < 4; i++) {
      if (!(abs(c[i]) < 1.e20 && r[i] >= 0 && r[i] < 1.e20 && s[i] >= 0 && s[i] < 1.e20))
        throw Bad{};
      for (auto x : b[i])
        if (!(abs(x) < 1.e20))
          throw Bad{};
    }
  }
  VI state() const {
    VI out;
    for (int i = 0; i < 4; i++) {
      double w = 0;
      for (int j = 0; j < 4; j++)
        w += abs(b[j][i]) * r[j];
      out[i] = {c[i], up(w)};
    }
    return out;
  }
  VI tangent() const {
    VI out;
    for (int i = 0; i < 4; i++) {
      double w = 0;
      for (int j = 1; j < 4; j++)
        w += abs(b[j][i]) * s[j];
      out[i] = {b[0][i], up(w)};
    }
    return out;
  }
};
// x + v·z + state error. The tangent uses the same v with a
// different coefficient box and a separate error bound.
struct T {
  double x = 0;
  V v{};
  double r = 0, d = 0;   // state and tangent errors
  double yr = 0, yd = 0; // max deviations
  double z = 0;          // max state
  void bounds(const V &rr, const V &ss) {
    double a = r, b = d;
    for (int i = 0; i < 4; i++) {
      a += abs(v[i]) * rr[i];
      b += abs(v[i]) * ss[i];
    }
    yr = wide(a);
    yd = wide(b);
    z = wide(yr + abs(x));
  }
};
using JT = std::array<T, 4>;
// Linear combinations of terms and products. Also accumulate absolute
// sums z, yd before applying the final rounding allowances.
struct Acc {
  double x = 0;
  V v{};
  double r = 0, d = 0, z = 0, yd = 0;
  void prod(const T &a, const T &b) {
    x += a.x * b.x;
    for (int i = 0; i < 4; i++)
      v[i] += a.x * b.v[i] + a.v[i] * b.x;
    r += abs(a.x) * b.r + abs(b.x) * a.r + a.yr * b.yr;
    d += abs(a.x) * b.d + abs(b.x) * a.d + a.yr * b.yd + a.yd * b.yr;
    z += a.z * b.z;
    yd += a.z * b.yd + a.yd * b.z;
  }
  void add(double k, const Acc &a) {
    x += k * a.x;
    for (int i = 0; i < 4; i++)
      v[i] += k * a.v[i];
    double w = abs(k);
    r += w * a.r;
    d += w * a.d;
    z += w * a.z;
    yd += w * a.yd;
  }
  void add(double k, const T &a) {
    x += k * a.x;
    for (int i = 0; i < 4; i++)
      v[i] += k * a.v[i];
    double w = abs(k);
    r += w * a.r;
    d += w * a.d;
    z += w * a.z;
    yd += w * a.yd;
  }
  void add(double c) {
    x += c;
    z += abs(c);
  }
  T finish(double f, const Box &u) const {
    T a;
    a.x = f * x;
    for (int i = 0; i < 4; i++)
      a.v[i] = f * v[i];
    a.r = wide(f * (r + z * 0x1p-40));
    a.d = wide(f * (d + yd * 0x1p-40));
    a.bounds(u.r, u.s);
    return a;
  }
};
// Componentwise nonnegative bounds for both series tails.
struct Abs {
  V a{}, b{};
  void add(const JT &x) {
    for (int i = 0; i < 4; i++) {
      a[i] += x[i].z;
      b[i] += x[i].yd;
    }
  }
  void add(const Abs &x) {
    for (int i = 0; i < 4; i++) {
      a[i] += x.a[i];
      b[i] += x.b[i];
    }
  }
  void grow(double f) {
    for (int i = 0; i < 4; i++) {
      a[i] = wide(a[i] * f);
      b[i] = wide(b[i] * f);
    }
  }
  bool dominates(const Abs &v) const {
    for (int i = 0; i < 4; i++)
      if (!(a[i] >= v.a[i] && b[i] >= v.b[i]))
        return false;
    return true;
  }
  template <class X, class Y> void term(int i, double f, const X &x, int p, const Y &y, int q) {
    a[i] += f * (x.a[p] * y.a[q]);
    b[i] += f * (x.a[p] * y.b[q] + x.b[p] * y.a[q]);
  }
  void bilinear(double k, const Abs &x, const Abs &y) {
    term(0, 1, x, 0, y, 0);
    term(0, k * k, x, 0, y, 1);
    term(1, 1, x, 0, y, 1);
    term(2, k, x, 2, y, 3);
    term(3, 1, x, 0, y, 3);
    for (int i = 0; i < 2; i++) {
      double f = i ? 1. / 3 : k * k / 6;
      term(i, f * k * k, x, 1, y, 1);
      term(i, f * k, x, 1, y, 3);
      term(i, f, x, 3, y, 3);
    }
  }
  void linear(double k, const Abs &x) {
    a[0] += k * x.a[2] / 4;
    b[0] += k * x.b[2] / 4;
    a[2] += x.a[3];
    b[2] += x.b[3];
    a[3] += x.a[2];
    b[3] += x.b[2];
  }
};
constexpr int deg = 13;
struct End {
  V c, e, d;
  M b;
  double rel;
};
// One time step in the polynomial variables (R, h, a, b).
// Here p=k²h, H=kb, L=base+ka and base=0 on the vertex chart.
// The argument h is the time step, independent of the state h.
End advance(const Box &u, double h) {
  double k = u.k;
  bool vertex = u.vertex;
  JT a[deg + 1]{};
  for (int i = 0; i < 4; i++) {
    T &z = a[0][i];
    z.x = u.c[i];
    for (int j = 0; j < 4; j++)
      z.v[j] = u.b[j][i];
    z.bounds(u.r, u.s);
  }
  for (int n = 0; n < deg; n++) {
    Acc x[7]{};
    for (int j = 0; j <= n; j++) {
      auto &b = a[j], &c = a[n - j];
      x[0].prod(b[0], c[0]);
      x[1].prod(b[0], c[1]);
      x[2].prod(b[1], c[1]);
      x[3].prod(b[1], c[3]);
      x[4].prod(b[3], c[3]);
      x[5].prod(b[2], c[3]);
      x[6].prod(b[0], c[3]);
    }
    Acc Z;
    Z.add(k * k / 3, x[2]);
    Z.add(k / 3, x[3]);
    Z.add(1. / 3, x[4]);
    Acc r, p, l, b;
    if (n == 0) {
      r.add(vertex ? .5 : .25);
      if (vertex)
        b.add(1);
    }
    r.add(-1, x[0]);
    r.add(k * k, x[1]);
    r.add(-k / 4, a[n][2]);
    r.add(-k * k / 2, Z);
    p.add(1, x[1]);
    p.add(-1, Z);
    if (!vertex)
      l.add(1, a[n][3]);
    l.add(k, x[5]);
    b.add(-1, a[n][2]);
    b.add(-1, x[6]);
    double f = h / (n + 1);
    a[n + 1][0] = r.finish(f, u);
    a[n + 1][1] = p.finish(f, u);
    a[n + 1][2] = l.finish(f, u);
    a[n + 1][3] = b.finish(f, u);
  }
  Abs tail, all, top;
  top.add(a[deg]);
  tail.linear(k, top);
  for (int j = 0; j <= deg; j++) {
    Abs b;
    b.add(a[j]);
    all.add(a[deg - j]);
    tail.bilinear(k, b, all);
  }
  tail.grow(1.);
  all.grow(1.);
  Abs e = tail;
  e.grow(1.2 * h / (deg + 1));
  for (int n = 0;; n++) {
    Abs b = tail;
    b.linear(k, e);
    b.bilinear(k, all, e);
    b.bilinear(k, e, all);
    b.bilinear(k, e, e);
    b.grow(h / (deg + 1));
    if (e.dominates(b))
      break;
    if (n > 12)
      throw Bad{};
    e = b;
    e.grow(1.12);
  }
  End out;
  for (int i = 0; i < 4; i++) {
    Acc v;
    for (int j = 0; j <= deg; j++)
      v.add(1., a[j][i]);
    T b = v.finish(1., u);
    out.c[i] = b.x;
    for (int j = 0; j < 4; j++)
      out.b[j][i] = b.v[j];
    out.e[i] = up(b.r + e.a[i]);
    out.d[i] = up(b.d + e.b[i]);
    if (!(out.e[i] < 1.e10 && out.d[i] < 1.e10))
      throw Bad{};
  }
  // Integrate (delta log L)' = delta H
  out.rel = (u.rel < 0 ? -1. : wide(u.rel + h * k * (all.b[3] + e.b[3])));
  if (u.dmode) {
    I r0(u.c[0], a[0][0].yr);
    double y = 0;
    for (int n = 1; n <= deg; n++)
      y += a[n][0].z;
    I R(r0.x, wide(r0.r + y + e.a[0]));
    double m = R.mag();
    double L = wide(k * (all.a[2] + e.a[2]));
    if (m < 1.5 && L < .05 && u.rel >= 0 && u.rel < 1.e20) {
      I p = wide(k * k * (all.a[1] + e.a[1])), H = wide(k * (all.a[3] + e.a[3]));
      I T = (I(.25) - R * R).mag() + m * p + L / 4 + (p * p + p * H + H * H) / 6;
      I beta = (T + 8 * L) / (I(2) - m);
      I D = 1 - h * beta;
      I src = 2 * I(wide(all.b[0] + e.b[0])) / (I(2) - m);
      out.rel = D.lo() > .1 ? ((u.rel + h * src) / D).mag() : -1.;
    } else
      out.rel = -1.;
  }
  return out;
}

void relabel(const Box &u, End &v, double f) {
  // New k=f*old k. Only for non-vertex chart, all scaling dyadic.
  V scale{1., 1 / (f * f), 1 / f, 1 / f};
  for (int i = 0; i < 4; i++) {
    v.c[i] *= scale[i];
    v.e[i] = up(v.e[i] * scale[i] + roundbound(abs(v.c[i])));
    v.d[i] = up(v.d[i] * scale[i]);
    for (int j = 0; j < 4; j++) {
      v.b[j][i] *= scale[i];
      v.e[i] = up(v.e[i] + u.r[j] * roundbound(abs(v.b[j][i])));
      v.d[i] = up(v.d[i] + u.s[j] * roundbound(abs(v.b[j][i])));
    }
  }
}
bool frameD(M &b) {
  M m{};
  double y = norm(b[0]);
  if (!(y > 1.e-50))
    return false;
  for (int i = 0; i < 4; i++)
    m[0][i] = b[0][i] / y;
  double h = std::hypot(m[0][0], m[0][1]);
  if (h < .95)
    return false;
  m[1] = {-m[0][1] / h, m[0][0] / h, 0, 0};
  for (int i = 2; i <= 3; i++) {
    double z = std::hypot(b[i][2], b[i][3]);
    if (!(z > 1.e-30))
      return false;
    m[i] = {0, 0, b[i][2] / z, b[i][3] / z};
  }
  if (abs(dot(m[2], m[3])) > .65)
    m[3] = {0, 0, -m[2][3], m[2][2]};
  b = m;
  return true;
}
// Frame selection affects efficiency only. The inclusion proof uses
// interval inversion of the selected numerical matrix in enclose().
void chooseFrame(M &b) {
  M q{};
  for (int i = 0; i < 4; i++) {
    double l = norm(b[i]);
    if (!(l > 1.e-50 && l < 1.e30))
      throw Bad{};
    for (auto &v : b[i])
      v /= l;
    V w = b[i];
    for (int j = 0; j < i; j++) {
      double a = dot(w, q[j]);
      for (int k = 0; k < 4; k++)
        w[k] -= a * q[j][k];
      if (j == 0 && abs(a) > .35)
        b[i] = w;
    }
    l = norm(w);
    if (!(l > 1.e-10))
      throw Bad{};
    for (int j = 0; j < 4; j++)
      q[i][j] = w[j] / l;
    if (l < .7)
      b[i] = q[i];
    l = norm(b[i]);
    for (auto &v : b[i])
      v /= l;
  }
}
Box enclose(const Box &u, const End &v) {
  Box w = u;
  w.c = v.c;
  w.b = v.b;
  if (!u.dmode || abs(u.c[2]) + abs(u.c[3]) > .15 || !frameD(w.b))
    chooseFrame(w.b);
  MI a = invert(w.b);
  double dl = 0;
  for (int i = 0; i < 4; i++) {
    double r = 0, s = 0;
    for (int j = 0; j < 4; j++) {
      r += a[i][j].mag() * v.e[j];
      s += a[i][j].mag() * v.d[j];
    }
    for (int j = 0; j < 4; j++) {
      I f = 0;
      for (int k = 0; k < 4; k++)
        f = f + a[i][k] * v.b[j][k];
      r += f.mag() * u.r[j];
      if (i == 0 && j == 0)
        dl = f.lo();
      else
        s += f.mag() * u.s[j];
    }
    w.r[i] = wide(r);
    w.s[i] = wide(s);
  }
  dl = (I(dl) - w.s[0]).lo();
  if (!(dl > tiny))
    throw Bad{};
  w.s[0] = 1;
  for (int j = 1; j < 4; j++)
    w.s[j] = up(w.s[j] / dl);
  w.rel = (v.rel < 0 ? -1. : up(v.rel / dl));
  w.check();
  return w;
}
Box step(const Box &u, double h) {
  End v = advance(u, h);
  double f = 1;
  if (!u.vertex && v.c[1] > 0 && v.c[1] < .025 && v.c[0] < -.3 &&
      abs(v.c[2]) + abs(v.c[3]) < .12) {
    f = .5;
  }
  if (!u.vertex && v.c[1] > 3.5 && u.k < 1)
    f = 2.;
  if (f != 1)
    relabel(u, v, f);
  Box w = enclose(u, v);
  w.k *= f;
  w.t += h;
  w.check();
  return w;
}
bool excluded(const Box &u) {
  auto [R, h, a, b] = u.state();
  double k = u.k;
  if (h.hi() < 0 || R.hi() < -.708)
    return true;
  I Z = (sq(k * h) + k * h * b + sq(b)) / 3.;
  I d = 4 * R * h - 2 * Z;
  I L = double(!u.vertex) + k * a;
  I G = (4. - L + k * k * d) / 6.;
  if (G.lo() > 1. || (8. * G * G * G * L).lo() > 1.)
    return true;
  I dl = std::min(1., L.lo());
  if (!u.vertex && dl.x > .1 && (3 * d - 2 * sq(a) / (dl * dl * dl)).lo() > 0)
    return true;
  return false;
}
double uppernorm(I a, I b) { return up(std::sqrt(sq(a.mag()).hi() + sq(b.mag()).hi())); }

double stableNorm(I y, I h, I a, I b, double k) {
  I w = y - k * k * h / 3 + k * (a - 2 * b) / 12;
  I x = a + b / 4;
  return max(w.mag(), up(std::sqrt(sq(x).hi() + (15 * sq(b) / 16).hi())));
}
bool eplus(const Box &u) {
  auto [r, p, l, h] = u.state();
  double k = u.k;
  I a = l - double(u.vertex);
  if (p.mag() > .05 || stableNorm(r - .5, p, a, h, k) > .05)
    return false;
  auto [y, t, m, b] = u.tangent();
  return t.lo() > stableNorm(y, t, m, b, k) || (-t).lo() > stableNorm(y, t, m, b, k);
}

// Axis jet arithmetic in radial and ratio parameters and their
// mixed derivative. Mixed derivatives supply removable quotient bounds.
struct AD {
  I x, u, v, w;
  AD() = default;
  AD(double a) : x(a) {}
  explicit AD(I a) : x(a) {}
  AD(I a, I b, I c, I d) : x(a), u(b), v(c), w(d) {}
};
AD operator+(AD a, AD b) { return {a.x + b.x, a.u + b.u, a.v + b.v, a.w + b.w}; }
AD operator-(AD a) { return {-a.x, -a.u, -a.v, -a.w}; }
AD operator-(AD a, AD b) { return a + (-b); }
AD operator*(AD a, AD b) {
  return {a.x * b.x, a.u * b.x + a.x * b.u, a.v * b.x + a.x * b.v,
          a.w * b.x + a.x * b.w + a.u * b.v + a.v * b.u};
}
AD operator*(double c, AD b) { return {c * b.x, c * b.u, c * b.v, c * b.w}; }
AD operator/(AD b, double c) { return {b.x / c, b.u / c, b.v / c, b.w / c}; }
AD inv(AD a) {
  I d = inv(a.x);
  return {d, -a.u * d * d, -a.v * d * d, (2 * a.u * a.v * d - a.w) * d * d};
}
AD operator/(AD a, AD b) { return a * inv(b); }
AD root(AD a) {
  I x = root(a.x), d = inv(2 * x);
  return {x, d * a.u, d * a.v, d * (a.w - 2 * a.u * a.v * d * d)};
}

template <class D> using J4 = std::array<D, 4>;
template <class D> J4<D> convert(int face, double x, D r, D q, D dr, D g, D dg) {
  double c = face == 0 ? 1. : face == 1 ? -.5 : -2.;
  D sq = root(2 * x * q), V = sq * dg / (2 * x * g);
  D R = dr / (2 * sq);
  D p = V + 2 * (dr - (x + c)) / (3 * sq);
  D H = p - 3 * V;
  D L = 4 - 6 * r * g + 4 * R * p - 2 * (p * p + p * H + H * H) / 3;
  return {R, p, L, H};
}
// Power series at x=0, with an a priori certificate per interval
// pair=0,1 (g,P), 2,3 (g,D), 4,5 (P,D). The first member is
// r on even indices and r*t on odd indices, reversed for the second.
struct Jet {
  int pair;
  I r, t;
};
template <class D> J4<D> initial(int N, int pair, double x, D r, D t) {
  assert(10 <= N && N <= 120);
  int face = pair / 2;
  D a = (pair % 2) ? t : 1., b = (pair % 2) ? 1. : t;
  D g0 = face == 2 ? 0. : a, P = face == 1 ? 0. : face == 0 ? b : a, D0 = face == 0 ? 0. : b;
  D g[124], Q[124], W[124], Y[124];
  g[0] = g0;
  g[1] = x * (P - 2 * g0 * (1 - r * g0));
  Y[0] = D0 - 2 * (1 - r * g0) * (P - g0);
  Q[0] = 1.;
  Q[1] = x * (3 * r * g0 - 1.);
  for (int n = 0; n <= N; n++) {
    if (n > 0) {
      D v{};
      for (int j = 0; j < n; j++)
        v = v + g[j] * W[n - 1 - j];
      Y[n] = (x * r * v) / n;
    }
    g[n + 2] = (x * x * Y[n]) / ((n + 1) * (n + 2));
    Q[n + 2] = (6 * x * r * g[n + 1]) / ((n + 2) * (n + 3));
    D v = -10 * Y[n];
    for (int j = 1; j <= n; j++)
      v = v - (n + 3 + 2 * j) * Q[j] * W[n - j];
    W[n] = v / (n + 3);
  }
  Q[N + 3] = (6 * x * r * g[N + 2]) / ((N + 3) * (N + 4));
  D gs{}, ds{}, qs{}, rs{};
  for (int j = 0; j <= N + 2; j++) {
    gs = gs + g[j];
    ds = ds + j * g[j];
  }
  for (int j = 0; j <= N + 3; j++) {
    qs = qs + Q[j];
    rs = rs + (j + 1) * Q[j];
  }
  // Uniform polynomial weights |x| + eta |x_r| + eta |x_t| + eta^2 |x_rt|
  constexpr double eta = 0x1p-5;
  auto wt = [](D v) {
    if constexpr (std::is_same_v<D, I>)
      return v.mag();
    else
      return wide(v.x.mag() + eta * (v.u.mag() + v.v.mag()) + eta * eta * v.w.mag());
  };
  double A = wt(r), Qsum = 0, Gsum = 0, Wsum = 0, Rem1 = 0, Rem2 = 0;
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
  double wtW = wide((Rem2 + 10 * x * A * Rem1 / (N + 1) / (N + 4)) / (1. - Qsum) * 2);
  double gt, qt;
  for (int it = 0;; it++) {
    double yt = wide(x * A * (Rem1 + Gsum * wtW) / (N + 1) * 1.2);
    gt = wide(yt * x * x / ((N + 2) * (N + 3)));
    qt = wide(6 * x * A * gt / ((N + 4) * (N + 5)));
    double yt1 = wide(x * A * (Rem1 + Gsum * wtW + gt * (Wsum + wtW)) / (N + 1));
    double wt1 = wide(Rem2 + 10 * yt / (N + 4) + Qsum * wtW + 3 * qt * (Wsum + wtW));
    if (yt >= yt1 && wtW >= wt1)
      break;
    if (it > 10 || !(wtW < 1.e10))
      throw Bad{};
    wtW = wt1 * 1.5;
  }
  // g_n tail with weights n. Q_n tail with weights n+1.
  auto grow = [](D &v, double err) {
    if constexpr (std::is_same_v<D, I>)
      v.r = wide(v.r + err);
    else {
      v.x.r = wide(v.x.r + err);
      v.u.r = wide(v.u.r + err / eta);
      v.v.r = wide(v.v.r + err / eta);
      v.w.r = wide(v.w.r + err / (eta * eta));
    }
  };
  grow(gs, gt);
  grow(ds, wide(gt * (N + 3)));
  grow(qs, qt);
  grow(rs, wide(qt * (N + 5)));
  return convert(pair / 2, x, r, qs, rs, gs, ds);
}
I divpos(I a, I b) {
  if (!(b.lo() > 0))
    throw Bad{};
  return a / b;
}
Box axis(const Jet &j, double x, int N, double *splitratio) {
  int pair = j.pair;
  auto c = initial(N, pair, x, I(j.r.x), I(j.t.x));
  auto v = initial(N, pair, x, AD(j.r, 1., 0., 0.), AD(j.t, 0., 1., 0.));
  bool vertex = c[2].x < .25;
  double rel = -1.;
  bool dregion = pair == 5 && abs(j.t.x - .5) < .005;
  if ((vertex && j.t.lo() <= 0.001) || dregion) {
    double tc = dregion ? .5 : 0.;
    I t(tc, up(abs(j.t.x - tc) + j.t.r));
    auto w = initial(N, pair, x, AD(j.r, 1., 0., 0.), AD(t, 0., 1., 0.));
    if (!dregion && w[2].v.lo() > 0)
      rel = divpos(w[2].w, w[2].v).mag();
    if (dregion && !vertex && w[2].x.lo() > .8 && w[0].x.mag() < 1.5) {
      double lower = max(max(0., max(w[2].v.lo(), (-w[2].v).lo())) / w[2].x.mag(),
                         max(w[3].v.lo(), (-w[3].v).lo()));
      if (lower > 1.e-4)
        rel = wide(2.7 * uppernorm(w[2].w / w[2].x, w[3].w) / lower);
    }
    for (int i = 2; i <= (dregion ? 3 : 2); i++) {
      auto a = w[i].w * (j.t - tc);
      if (a.r < v[i].u.r)
        v[i].u = a;
      I y = w[i].v * (I(j.t.x) - tc);
      if (dregion && i == 2)
        y = y + 1;
      if (y.r < c[i].r)
        c[i] = y;
    }
  }
  if (vertex && rel < 0 && v[2].x.lo() > 0)
    rel = divpos(v[2].u, v[2].x).mag();
  Box u{};
  End e{};
  u.r[0] = j.r.r;
  u.r[1] = j.t.r;
  u.s[0] = 1.;
  u.vertex = vertex;
  u.dmode = dregion && !vertex;
  e.rel = rel;
  for (int i = 0; i < 4; i++) {
    c[i].check();
    v[i].u.check();
    v[i].v.check();
    if (!vertex && i == 2)
      c[i] = c[i] - 1.;
    e.c[i] = c[i].x;
    e.e[i] = wide(c[i].r + j.r.r * v[i].u.r + j.t.r * v[i].v.r);
    e.b[0][i] = v[i].u.x;
    e.b[1][i] = v[i].v.x;
    e.d[i] = v[i].u.r;
  }
  *splitratio = j.r.r * norm(e.b[0]) / (1.e-60 + j.t.r * norm(e.b[1]));
  // Complete columns with the two axes yielding largest approximate determinant.
  double best = 0;
  int k = 0, l = 1;
  for (int i = 0; i < 4; i++)
    for (int j = i + 1; j < 4; j++) {
      double d = abs(e.b[0][i] * e.b[1][j] - e.b[1][i] * e.b[0][j]);
      if (d > best) {
        best = d;
        k = i;
        l = j;
      }
    }
  int d = 2;
  for (int i = 0; i < 4; i++)
    if (i != k && i != l)
      e.b[d++][i] = 1.;
  if (u.dmode) {
    e.b[2] = {0., 0., 1., 0.};
    e.b[3] = {0., 0., 0., 1.};
  }
  return enclose(u, e);
}

MI eigenA() {
  I nu = (root(I(5.)) - 1.) / 2.;
  MI m{};
  m[0] = {3 / (2 * (2 + nu)), 1.5, 0., -3 / (2 * (2 + nu) * (1 + nu))};
  m[1] = {nu, 2 * nu - 1, 0., 1.};
  m[2] = {0., 1., 0., 1.};
  m[3] = {.25, .875, 1., -.625};
  return m;
}
MI inverseA() {
  I s = root(I(5.));
  MI m{};
  m[0] = {s / 15 + I(1) / 3, I(1) / 6 + s / 10, -s / 6 - I(1) / 3, -s / 10 - I(1) / 6};
  m[1] = {.5 + 3 * s / 10, -.25 - s / 20, .25, s / 20 + .25};
  m[2] = {-1., .5, .125, .5};
  m[3] = {0., 0., 1., 0.};
  return m;
}

constexpr double au = .03125, av = 1. / 256, al = 1. / 2048, as = .0625, ar = 2.;
bool ablock(const Box &u) {
  if (!u.vertex || abs(u.c[0] - 1) > .1 || abs(u.c[1] - 1.) > .1 || abs(u.c[2]) > .02 ||
      abs(u.c[3] - 1) > .1)
    return false;
  static const MI m = inverseA();
  V d{}, t{};
  double low = 0;
  for (int i = 0; i < 4; i++) {
    I center = 0;
    for (int j = 0; j < 4; j++)
      center = center + m[i][j] * (I(u.c[j]) - double(j != 2));
    double r = center.mag(), s = 0;
    for (int j = 0; j < 4; j++) {
      I x = 0;
      for (int k = 0; k < 4; k++)
        x = x + m[i][k] * u.b[j][k];
      r += x.mag() * u.r[j];
      if (i || j)
        s += x.mag() * u.s[j];
      else
        low = max(x.lo(), (-x).lo());
    }
    d[i] = up(r);
    t[i] = up(s);
  }
  low = I(low - t[0]).lo();
  return d[0] <= au && d[1] <= av && d[2] <= av && d[3] <= al && low > 0 && t[1] <= as * low &&
         t[2] <= as * low && u.rel >= 0 && u.rel <= ar * low;
}
Box aedge(I l, I d) {
  MI a = eigenA();
  End v{};
  Box u{};
  u.vertex = true;
  u.r = {d.r, av, av, l.r};
  u.s = {1., as, as, ar * al};
  v.rel = ar;
  for (int i = 0; i < 4; i++) {
    I c = double(i != 2) + a[0][i] * d.x + a[3][i] * l.x;
    v.c[i] = c.x;
    double e = c.r, w = 0;
    for (int j = 0; j < 4; j++) {
      v.b[j][i] = a[j][i].x;
      e += a[j][i].r * u.r[j];
      w += a[j][i].r * u.s[j];
    }
    v.e[i] = up(e);
    v.d[i] = up(w);
  }
  return enclose(u, v);
}

Box split(const Box &u, int j, bool pos) {
  Box w = u;
  V e{};
  double h = u.r[j] / 2;
  if (!(h > tiny))
    throw Bad{};
  for (int i = 0; i < 4; i++) {
    I a = I(u.c[i]) + I(u.b[j][i]) * (pos ? h : -h);
    w.c[i] = a.x;
    e[i] = a.r;
  }
  auto inv = invert(u.b);
  w.r[j] = h;
  for (int i = 0; i < 4; i++) {
    double d = 0;
    for (int k = 0; k < 4; k++)
      d += inv[i][k].mag() * e[k];
    w.r[i] = wide(w.r[i] + d);
  }
  w.depth++;
  return w;
}
bool doubleTest(const Box &u) {
  if (!u.dmode || u.c[0] > -.35 || u.k > .1)
    return false;
  auto [r, p, a, b] = u.state();
  double k = u.k;
  if (r.hi() > -.40001 || k * k * p.lo() < 1.0001e-7 || k * k * p.hi() > 9.999e-7 ||
      k * uppernorm(a, b) > 9.999e-7 || r.mag() > .54)
    return false;
  auto [y, t, m, z] = u.tangent();
  double Y = max(y.lo(), (-y).lo());
  if (!(Y > 0 && t.mag() < 9.99 * p.lo() * Y))
    return false;
  if (u.rel >= 0 && u.rel < 2.99 * Y)
    return true;
  I w = sq(a) + sq(b);
  return w.lo() > 0 && uppernorm(m, z) < 3.99 * Y * std::sqrt(w.lo());
}
struct Driver {
  long n = 0, budget = 5000, ne = 0, nx = 0, ns = 0;
  double maxrad = .015;
  int maxdepth = 80;
  bool weak = false, allowA = true;
  long nA = 0, nD = 0;
  // Look for an exclusion without carrying the actual tangent.
  bool drop(Box w) {
    w.s = {1., 0., 0., 0.};
    for (int i = 0; i < 22 && maximum(w.r) < .4; i++) {
      try {
        w = step(w, h(w));
      } catch (Bad &) {
        return false;
      }
      if (excluded(w))
        return true;
      w.s = {1., 0., 0., 0.};
    }
    return false;
  }
  double h(const Box &u) const {
    double s = max(abs(u.c[0]), max(abs(u.k * u.c[3]) * .5, abs(u.k * u.k * u.c[1]) * .6));
    return s > 5 ? .03125 : s > 2.3 ? .0625 : s > 1.1 ? .125 : .25;
  }
  bool run(Box u) {
    while (true) {
      if (++n > budget)
        return false;
      if (excluded(u)) {
        nx++;
        return true;
      }
      if (!weak && eplus(u)) {
        ne++;
        return true;
      }
      if (!weak && allowA && ablock(u)) {
        nA++;
        return true;
      }
      if (!weak && doubleTest(u)) {
        nD++;
        return true;
      }
      if (u.t > 100 || u.depth > maxdepth || maximum(u.s) > 15.) {
        if (drop(u)) {
          nx++;
          return true;
        }
        return false;
      }
      int i = std::max_element(u.r.begin(), u.r.end()) - u.r.begin();
      if (u.r[i] > maxrad) {
        if (drop(u)) {
          nx++;
          return true;
        }
        ns++;
        return run(split(u, i, false)) && run(split(u, i, true));
      }
      try {
        u = step(u, h(u));
      } catch (Bad &) {
        return false;
      }
    }
  }
};

// Revert to the axis box and bisect if phase-space subdivision does
// not certify every continuation. Each accepted branch uses either the
// analytic bounds, an exclusion, or a transversality test.
struct Cover {
  long nc = 0, na = 0, nj = 0, nf = 0, np = 0, nx = 0, ne = 0, sl = 0, ff = 0;
  double dmax = .02;
  int budget = 500;
  int maxdepth = 70;
  long nD = 0, nA = 0;

  bool process(Jet j, int depth = 0) {
    nc++;
    sl = max<long>(sl, depth);
    if (nc > 2000000)
      return false;

    double a = max(0., j.r.lo()), b = max(0., j.t.lo());
    if ((j.pair == 1 || j.pair == 3) && a * b > 1.01)
      return true;
    if (j.pair == 5 && a * b > 8.01)
      return true;
    double first = (j.pair % 2 == 0 ? a : a * b), second = (j.pair % 2 == 0 ? a * b : a);
    double g = j.pair < 4 ? first : 0.;
    double P = j.pair < 2 ? second : j.pair >= 4 ? first : 0.;
    double D = j.pair >= 2 ? second : 0.;
    if (g / 2 + 3 * P / 16 + D / 48 > 1.00001)
      return true;
    double bskip = j.pair == 3 || j.pair == 5 ? .018 : .075;
    double ur = j.r.r / (j.r.x + 1), vt = j.t.r / (j.t.x + bskip);
    double res = vt;
    double td = abs(j.t.x - .5);
    bool special = j.pair == 5 && td <= .03 && abs(j.r.x - .5) < .25;
    if (special)
      res = j.t.r / (.035 + td);
    if (j.t.x < .01)
      res = max(res, j.t.r / (10 * j.t.x + .0002));
    bool dor = ur >= .5 * res;
    if (ur <= .2 && vt <= .5) {
      try {
        na++;
        double x;
        int n;
        {
          if ((j.pair == 3 || j.pair == 5) && j.t.x <= .125) {
            x = .5;
            n = 34;
          } else if ((j.pair == 1 || j.pair == 4 || j.pair == 5) && j.t.x <= .35) {
            x = .375;
            n = 30;
          } else {
            x = .25;
            n = 26;
          }
        }
        Box u;
        double score;
        while (true) {
          try {
            u = axis(j, x, n, &score);
            break;
          } catch (Bad &) {
            if (x <= .03125)
              throw;
            x *= .5;
            n = 24;
          }
        }
        if (excluded(u)) {
          np++;
          return true;
        }
        Driver d;
        d.maxrad = dmax;
        d.budget = budget;
        if (special && td < .01) {
          d.maxrad = .005;
          d.budget = (j.t.r < max(td * .05, 1.e-10) || j.r.r < .003) ? 8000 : 900;
        }
        if (special && td < .005 && j.r.r < .003 && j.t.r > max(.05 * td, 1.e-10))
          dor = false;
        if (ur > 0.015 * res && ur < 30 * res && !(special && td < .005 && j.r.r < .003))
          dor = score > .45;
        if (maximum(u.r) < .22 && d.run(u)) {
          np++;
          nj += d.n;
          nx += d.nx;
          ne += d.ne;
          nD += d.nD;
          nA += d.nA;
          ff = max(ff, d.n);
          return true;
        }
        nj += d.n;
      } catch (Bad &) {
      }
    }
    if (depth >= maxdepth || (dor ? j.r.r : j.t.r) < 0x1p-47) {
      nf++;
      if (nf <= 4)
        printf("failed %d %g +- %g %g +- %g\n", j.pair, j.r.x, j.r.r, j.t.x, j.t.r);
      return false;
    }
    auto l = j, r = j;
    I &c = dor ? l.r : l.t, &d = dor ? r.r : r.t;
    double h = c.r / 2, a0 = c.x - h, b0 = c.x + h;
    if (c.x - a0 != h || b0 - c.x != h || c.x < 2 * h || !(h >= 0x1p-48))
      return false;
    c = I(a0, h);
    d = I(b0, h);
    return process(l, depth + 1) && process(r, depth + 1);
  }
};

void checkEnvironment() {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double smallest = std::numeric_limits<double>::min();
  assert(smallest * .5 > 0 && smallest * .5 * 2 == smallest);
}
bool edges() {
  for (int j = -1; j < 8; j++) {
    bool low = j < 0;
    Box u = low ? aedge(I(al / 2, al / 2), I(-au))
                : aedge(I(al), I(-au + (2 * j + 1) * au / 8, au / 8));
    Driver d;
    d.weak = low;
    d.allowA = false;
    d.maxrad = .012;
    d.budget = 200000;
    if (!d.run(u))
      return false;
  }
  return true;
}
struct Task {
  Jet j;
  Cover c;
  bool done = false;
  void run() {
    if (j.t.hi() < .016) {
      c.dmax = .012;
      c.budget = 1100;
    } else if (j.pair == 5 && abs(j.t.x - .5) < .016) {
      c.dmax = .015;
      c.budget = 600;
    }
    done = c.process(j);
  }
};
#ifndef PC3461_FACE_LIBRARY
int main(int argc, char **argv) {
  checkEnvironment();
  if (!edges()) {
    std::puts("Failed A+ section coverage.");
    return 1;
  }
  std::puts("PASS A+ exit sections.");
  std::vector<Task> tasks;
  for (int pair = 0; pair < 6; pair++) {
    double r = pair == 3 || pair == 5 ? 64. : pair == 4 || pair == 1 ? 4. : .5;
    std::vector<double> cuts;
    for (int i = 0; i <= 64; i++)
      cuts.push_back(i / 64.);
    for (int i : {8, 10, 12})
      cuts.push_back(std::ldexp(1., -i));
    if (pair == 5)
      for (int i : {7, 10, 14, 18, 22, 26, 30, 34}) {
        cuts.push_back(.5 - std::ldexp(1., -i));
        cuts.push_back(.5 + std::ldexp(1., -i));
      }
    std::sort(cuts.begin(), cuts.end());
    assert(cuts.front() == 0 && cuts.back() == 1);
    for (size_t i = 1; i < cuts.size(); i++) {
      double a = cuts[i - 1], b = cuts[i];
      I t((a + b) / 2, (b - a) / 2);
      assert(t.x - t.r == a && t.x + t.r == b && b > a);
      tasks.push_back(Task{Jet{pair, {r, r}, t}, Cover{}, false});
    }
  }
  // Start the most time-consuming independent boxes first.
  auto cost = [](const Task &t) {
    double a = t.j.t.x;
    return (t.j.pair == 5 && abs(a - .5) < .016 ? 20. : 0.) + (a < .016 ? 10. : 0.) +
           (t.j.pair == 3 ? 5. : 0.) - a;
  };
  std::sort(tasks.begin(), tasks.end(),
            [&](const Task &a, const Task &b) { return cost(a) > cost(b); });
  std::atomic<size_t> next = 0;
  auto work = [&]() {
    checkEnvironment();
    for (;;) {
      size_t i = next++;
      if (i >= tasks.size())
        break;
      tasks[i].run();
    }
  };
  int n = argc > 1 ? std::clamp(std::atoi(argv[1]), 1, 32) : 8;
  std::vector<std::thread> pool;
  for (int i = 1; i < n; i++)
    pool.emplace_back(work);
  work();
  for (auto &t : pool)
    t.join();
  long nA = 0, nD = 0, leaves = 0;
  for (auto &t : tasks) {
    if (!t.done) {
      std::printf("Failed sector %d, ratio %.16g +/- %.16g.\n", t.j.pair, t.j.t.x, t.j.t.r);
      return 1;
    }
    nA += t.c.nA;
    nD += t.c.nD;
    leaves += t.c.np;
  }
  if (!nA || !nD)
    return 1;
  std::printf("PASS six face sectors (%zu angular intervals, %ld accepted axis boxes, %ld A+ and "
              "%ld double-end tests).\n",
              tasks.size(), leaves, nA, nD);
}
#endif
