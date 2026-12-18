#include <iostream>
// Holomorphic multiple shooting for the limiting offsets. See tilt_offset.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <vector>
#if defined(__FAST_MATH__) || defined(NDEBUG)
#error Strict floating point and assertions required
#endif
using namespace std;
constexpr int N = 21, M = 9;
bool testing = false;
double tup(double x) {
  if (!(x >= 0 && x < 1e100))
    throw runtime_error("unbounded");
  return x * (1 + 1e-12) + 1e-290;
}
// Polynomial on the unit disk plus a uniform complex error.
template <int m> struct P {
  array<double, m + 1> a{};
  double e = 0;
  P(double d = 0) { a[0] = d; }
  double span(int k = 0) const {
    double r = e;
    for (int i = k; i <= m; i++)
      r += abs(a[i]);
    return r;
  }
  P operator-() const {
    P b = *this;
    for (auto &x : b.a)
      x = -x;
    return b;
  }
  friend P operator+(P b, const P &c) {
    double s = 0;
    for (int i = 0; i <= m; i++) {
      b.a[i] += c.a[i];
      s += abs(b.a[i]);
    }
    if (testing)
      b.e = tup(b.e + c.e + 0x1p-51 * s);
    return b;
  }
  friend P operator-(P b, const P &c) { return b + (-c); }
  friend P operator*(const P &b, const P &c) {
    P r;
    double tail = 0;
    for (int i = 0; i <= m; i++)
      for (int j = 0; j <= m - i; j++)
        r.a[i + j] += b.a[i] * c.a[j];
    if (testing) {
      double sum = c.e;
      for (int i = 0; i <= m; i++) {
        tail += abs(b.a[i]) * sum;
        sum += abs(c.a[m - i]);
      }
      r.e = tup(tail + (b.e + 0x1p-47 * b.span()) * sum);
    }
    return r;
  }
  friend P inv(const P &b) {
    P u(1 / b.a[0]);
    for (int i = 1; i <= m; i++) {
      for (int j = 1; j <= i; j++)
        u.a[i] -= b.a[j] * u.a[i - j];
      u.a[i] /= b.a[0];
    }
    if (testing) {
      double mn = abs(b.a[0]) - tup(b.span(1));
      if (!(mn > 0))
        throw runtime_error("inverse");
      u.e = tup((1 - b * u).span() / mn);
    }
    return u;
  }
  friend P operator/(const P &b, const P &c) { return b * inv(c); }
  friend P tsqrt(const P &b) {
    P u(sqrt(b.a[0]));
    for (int i = 1; i <= m; i++) {
      double z = b.a[i];
      for (int j = 1; j < i; j++)
        z -= u.a[j] * u.a[i - j];
      u.a[i] = z / (2 * u.a[0]);
    }
    if (testing) {
      if (!(b.a[0] > tup(b.span(1)) && u.a[0] > tup(u.span(1))))
        throw runtime_error("sqrt");
      u.e = tup((b - u * u).span() / (u.a[0] - tup(u.span(1))));
    }
    return u;
  }
  friend double tnorm(const P &x) { return tup(x.span()); }
  friend void tinflate(P &x, double v) {
    if (testing)
      x.e = tup(x.e + v);
  }
};
using I = P<0>;
#ifdef PC3461_VERTEX_CHART
#include "ends_vertex.hpp"
#else
using D = P<M>;
#endif
I hull(D x, double r = 0) {
  I a(x.a[0]);
  if (testing)
    a.e = tup(x.span(1) + r);
  return a;
}
#if defined(PC3461_FOUR)
using U = array<I, 6>;
#else
template <class V> using Vec = array<V, 4>;
template <class V> using Mat = Vec<Vec<V>>;
using T = Vec<D>;
using U = Vec<I>;
using A = Mat<I>;
#endif
// First-order jet for Jacobian bounds over the whole tube.
struct Jet {
  I v;
  U d;
  Jet(double a = 0) : v(a) {}
  Jet(I a) : v(a) {}
  friend Jet operator+(Jet a, const Jet &b) {
    a.v = a.v + b.v;
    for (int i = 0; i < int(a.d.size()); i++)
      a.d[i] = a.d[i] + b.d[i];
    return a;
  }
  Jet operator-() const {
    Jet c = *this;
    c.v = -v;
    for (auto &z : c.d)
      z = -z;
    return c;
  }
  friend Jet operator-(Jet a, const Jet &b) { return a + (-b); }
  friend Jet operator*(Jet a, const Jet &b) {
    for (int i = 0; i < int(a.d.size()); i++)
      a.d[i] = a.d[i] * b.v + a.v * b.d[i];
    a.v = a.v * b.v;
    return a;
  }
  friend Jet operator/(Jet a, const Jet &b) {
    I v = inv(b.v);
    a.v = a.v * v;
    for (int i = 0; i < int(a.d.size()); i++)
      a.d[i] = (a.d[i] - a.v * b.d[i]) * v;
    return a;
  }
  friend Jet tsqrt(Jet a) {
    a.v = tsqrt(a.v);
    for (auto &z : a.d)
      z = z / (2 * a.v);
    return a;
  }
  friend double tnorm(const Jet &x) {
    double s = x.v.span();
    for (auto z : x.d)
      s += 0x1p-10 * z.span();
    return tup(s);
  }
  friend void tinflate(Jet &x, double t) {
    tinflate(x.v, t);
    for (auto &z : x.d)
      tinflate(z, t * 1024);
  }
};
#ifndef PC3461_FOUR
// These ordinary doubles are only used to generate starting guesses.
double tsqrt(double x) { return sqrt(x); }
double tnorm(double x) { return abs(x); }
void tinflate(double &, double) {}
#include "tilt_cap.hpp"
template <class V> V omega() { return tsqrt(V(15)) / 4; }
template <class V> V H(const Vec<V> &s) {
  return omega<V>() * s[3] - .25 * s[2];
}
template <class V> V u(const Vec<V> &s) {
  return s[1] + s[0] / 3 - (s[2] - 2 * H(s)) / 12;
}
template <class V> Vec<V> cap(int f, V m, V t, V &Q) {
  auto [R, p, L, h, q] = capjet(f, m, t);
  Q = q;
  return {p, R - .5 - p / 3 + (L - 1 - 2 * h) / 12, L - 1,
          (h + (L - 1) / 4) / omega<V>()};
}
template <class V> Vec<V> step(Vec<V> y, double h, V &logq) {
  struct Row {
    V p, w, x, Y, H, u;
  };
  Row a[N + 1];
  V W = omega<V>();
  auto z = y;
  logq = 0;
  for (int n = 0; n <= N; n++) {
    a[n] = {z[0], z[1], z[2], z[3], H(z), u(z)};
    if (n == N)
      break;
    V r = V(h) / (n + 1);
    logq = logq + r * a[n].u;
    V P{}, B{}, X{}, Y{};
    for (int j = 0; j <= n; j++) {
      auto &s = a[j], &t = a[n - j];
      V g = s.u * t.p, k = (s.p * t.p + (s.p + s.H) * t.H) / 3;
      P = P + (g - k);
      B = B + (2 * g / 3 - k / 6 - s.u * t.u + (s.x + 2 * s.u) * t.H / 12);
      X = X + s.x * t.H;
      Y = Y + (.25 * s.x - s.u) * t.H;
    }
    z = {r * (.5 * z[0] + P), r * (B - z[1]), r * (a[n].H + X),
         r * (-W * z[2] - .25 * z[3] + Y / W)};
    for (int l = 0; l < 4; l++)
      y[l] = y[l] + z[l];
  }
  if (testing) {
    double c[N + 1], s = 0, f = 0, l = 0;
    for (int i = 0; i <= N; i++) {
      auto &q = a[i];
      c[i] = max({tnorm(q.p), tnorm(q.w), tnorm(q.x), tnorm(q.Y)});
      s += c[i];
    }
    for (int i = 0; i <= N; i++) {
      f += c[N - i];
      l += c[i] * f;
    }
    double b = h / (N + 1), e = tup(2 * b * (1.25 * c[N] + 5 * l));
    if (!(b * (1.25 * c[N] + 5 * l + e * (1.25 + 10 * s + 5 * e)) < e * .999))
      throw runtime_error("tail");
    for (auto &v : y)
      tinflate(v, e);
    tinflate(logq, tup(b * 1.7 * (c[N] + e)));
  }
  return y;
}
// Find an initial radial seed for the untrusted Newton iterations.
double initial(int face, double t) {
  double lo = 0, hi = face ? min(4., 20 / t) : min(1., 50 / t);
  for (int iter = 0; iter < 48; iter++) {
    double m = (lo + hi) / 2, q = 0;
    auto y = cap(face, m, t, q);
    bool high = false;
    for (double s = 0; s < 24;) {
      double r = .5 + u(y), p = y[0], h = H(y), l = 1 + y[2];
      double g = (4 - l + 4 * r * p - 2 * (p * p + p * h + h * h) / 3) / 6;
      if (r < -.75 || p < 0 || g < 0)
        break;
      if (g > 1 || 8 * g * g * g * l > 1) {
        high = true;
        break;
      }
      double dh = .32 / (1 + 2 * max({abs(r), abs(l), abs(h), abs(p)}));
      y = step(y, dh, q);
      s += dh;
    }
    if (high)
      hi = m;
    else
      lo = m;
  }
  return (lo + hi) / 2;
}
double mid(I a) { return a.a[0]; }
double norm(const U &z) {
  double s = 0;
  for (auto x : z)
    s += tnorm(x) * tnorm(x);
  return tup(sqrt(s + 1e-290));
}
double diff(const U &z) {
  double s = 0;
  for (auto x : z)
    s += x.e * x.e;
  return tup(sqrt(s + 1e-290));
}
D dot(U a, const T &b) {
  D d;
  for (int j = 0; j < 4; j++)
    d = d + mid(a[j]) * b[j];
  return d;
}
I dot(U a, const U &b) {
  I d;
  for (int j = 0; j < 4; j++)
    d = d + a[j] * b[j];
  return d;
}
#ifdef PC3461_VERTEX
#include "ends_passage.hpp"
#endif
#ifdef PC3461_VERTEX_CHART
T cap(int, D, D, D &);
Vec<Jet> cap(int, Jet, Jet, Jet &);
int chart_check(const D &, double, double, const D &, const T &, double);
#endif
struct Block {
  T z, f;
  U n;
  A L;
  D logq;
  double h = 0, alpha = 0, dq = 0, J = 0, room = 0;
  int k = 0;
#ifdef PC3461_VERTEX
  double scale = 0, outscale = 0;
#endif
  void eval() {
    Vec<Jet> b;
    Jet l;
    for (int i = 0; i < 4; i++) {
      b[i] = hull(z[i], room);
      b[i].d[i] = 1;
    }
#ifdef PC3461_VERTEX
    f = vstep(z, h, logq, scale, outscale);
    auto w = vstep(b, h, l, scale, outscale);
#else
    f = step(z, h, logq);
    auto w = step(b, h, l);
#endif
    for (int i = 0; i < 4; i++) {
      L[i] = w[i].d;
      J += diff(L[i]) * diff(L[i]);
      for (auto &v : L[i])
        v.e = 0;
    }
    J = tup(sqrt(J + 1e-290));
    dq = norm(l.d);
  }
  void project(const Block &next) {
    for (int i = 0; i < 4; i++) {
      n[i] = 0;
      for (int j = 0; j < 4; j++)
        n[i] = n[i] + next.n[j] * L[j][i];
      if (abs(mid(n[i])) > abs(mid(n[k])))
        k = i;
    }
    alpha = abs(mid(n[k]));
    for (auto &x : n)
      x = x / alpha;
  }
};
struct Path {
  D t, m;
  int face;
  vector<Block> a;
  U col;
  T first;
  D Q;
  double colerr = 0, Qerr = 0, mroom = 1e-7;
  void mesh(double goal) {
    D q;
    T z = cap(face, m, D(t.a[0]), q);
    for (double s = 0; s < goal;) {
      double peak = 0;
      for (auto v : z)
        peak = max(peak, abs(v.a[0]));
      Block b;
      b.z = z;
      b.h = .5 / (1 + 3 * peak);
      if (a.size() > 500 || peak > 10)
        throw runtime_error("seed");
      s += b.h;
      a.push_back(b);
      if (s < 16)
        z = step(z, b.h, q);
      else
        z = {};
    }
    a.push_back(Block());
  }
  void eval() {
    auto init = [&](auto rad, auto ratio, auto &q) {
#ifdef PC3461_VERTEX
      return vcap(face, rad, ratio, q, a[0].scale);
#else
      return cap(face, rad, ratio, q);
#endif
    };
    first = init(m, t, Q);
    Jet r(hull(m, mroom)), q;
    r.d[0] = 1;
    auto s = init(r, Jet(hull(t)), q);
    Qerr = tnorm(q.d[0]);
    for (int i = 0; i < 4; i++)
      col[i] = s[i].d[0];
    colerr = diff(col);
    for (auto &v : col)
      v.e = 0;
    a.back().n = {1, 0, 0, 0};
    for (int i = int(a.size()) - 2; i >= 0; i--) {
      auto &b = a[i];
      b.J = 0;
      b.eval();
      b.project(a[i + 1]);
      for (int j = 0; j < 4; j++)
        b.f[j] = b.f[j] - a[i + 1].z[j];
    }
    for (int j = 0; j < 4; j++)
      first[j] = first[j] - a[0].z[j];
  }
  // Numerical iteration only. Independently enclose its residual in check().
  void improve() {
    eval();
    int l = int(a.size()) - 1;
    vector<D> b(l + 1);
    b[l] = -a[l].z[0];
    for (int i = l; i-- > 0;)
      b[i] = (b[i + 1] - dot(a[i + 1].n, a[i].f)) / a[i].alpha;
    D dm = (b[0] - dot(a[0].n, first)) / mid(dot(a[0].n, col));
    m = m + dm;
    T v = first;
    for (int j = 0; j < 4; j++)
      v[j] = v[j] + mid(col[j]) * dm;
    for (int i = 0; i <= l; i++) {
      auto &z = a[i];
      int k = z.k;
      v[k] = v[k] + (b[i] - dot(z.n, v)) / mid(z.n[k]);
      for (int j = 0; j < 4; j++)
        z.z[j] = z.z[j] + v[j];
      T prev = v;
      for (int j = 0; j < 4; j++)
        v[j] = z.f[j] + dot(z.L[j], prev);
    }
  }
};
I value(D y, I z, int order = 0) {
  I s = 0;
  for (int j = M; j >= order; j--) {
    int a = 1;
    for (int i = 0; i < order; i++)
      a *= j - i;
    s = s * z + I(a) * y.a[j];
  }
  return s;
}
I ld(D y, I z, int order) {
  I a = value(y, z), b = value(y, z, 1) / a;
  if (order == 1)
    return b;
  return value(y, z, 2) / a - b * b;
}
double lower(I x) { return abs(mid(x)) - tup(x.e + abs(mid(x)) * 1e-13); }
double normM(A L) {
  double mx = 0;
  for (int i = 0; i < 4; i++) {
    double sum = 0;
    for (int j = 0; j < 4; j++) {
      I b = 0;
      for (int k = 0; k < 4; k++)
        b = b + L[k][i] * L[k][j];
      sum += tnorm(b);
    }
    mx = max(mx, sum);
  }
  return tup(sqrt(mx + 1e-290));
}
struct Cert : Path {
  // The driver interprets -1 and +1 as strict derivative signs. Add 4 if
  // curvature is greater than 1/50 throughout the requested interval.
  int check() {
    int l = a.size() - 1;
    vector<double> b(l + 1), room(l + 1), z0(l + 1), rt(l + 1), rp(l + 1),
        delta(l + 1);
    // Propagate the part orthogonal to the normal in groups of 16.
    vector<A> mats(l);
    vector<U> normcol(l);
    vector<array<double, 18>> gain(l), dep(l);
    auto &last = a[l].z;
    double rtube = tup(1.5 * a[l].room);
    double tail =
        tup(max(last[1].span(), last[2].span() + last[3].span()) + rtube);
    if (!(tail < .00004))
      throw runtime_error("end");
    for (int i = 0; i < l; i++) {
      auto &x = a[i];
      double s = 0;
      for (auto v : x.f)
        s += tnorm(v) * tnorm(v);
      delta[i] = tup(sqrt(s + 1e-290));
      rt[i] = norm(a[i].n);
      I sq = dot(x.n, x.n);
      A B;
      U v;
      I ns = dot(a[i + 1].n, a[i + 1].n);
      for (int j = 0; j < 4; j++) {
        auto &n = a[i + 1].n;
        for (int k = 0; k < 4; k++)
          B[j][k] = x.L[j][k] - n[j] * x.alpha * x.n[k] / ns;
        v[j] = dot(B[j], x.n) / sq;
      }
      mats[i] = B;
      normcol[i] = v;
      A Y{};
      for (int j = 0; j < 4; j++)
        Y[j][j] = 1;
      for (int k = 0; k < 16 && i >= k; k++) {
        U w;
        A Z;
        for (int j = 0; j < 4; j++) {
          w[j] = dot(Y[j], normcol[i - k]);
          for (int g = 0; g < 4; g++) {
            I h = 0;
            for (int n = 0; n < 4; n++)
              h = h + Y[j][n] * mats[i - k][n][g];
            Z[j][g] = h;
          }
        }
        dep[i][k] = norm(w);
        gain[i][k] = normM(Y);
        Y = Z;
      }
      z0[i] = normM(Y);
    }
    rt[l] = 1;
    double tmp = 0;
    for (auto v : first)
      tmp += tnorm(v) * tnorm(v);
    double fm = tup(sqrt(tmp + 1e-290)), rm = 0;
    double den = lower(dot(a[0].n, col));
    if (!(den > 0))
      throw runtime_error("singular");
    // Search for simultaneous strict bounds on all rows of the inverse.
    bool ok = false;
    for (int round = 0; round < 60; round++) {
      b[l] = tup(last[0].span() + 2.7 * tail * tail + 12 * tail * room[l]);
      for (int i = l; i-- > 0;) {
        auto &x = a[i];
        b[i] =
            tup((b[i + 1] + rt[i + 1] * (delta[i] + x.J * room[i])) / x.alpha);
      }
      auto err = tup(fm + colerr * rm);
      double rm1 = tup((b[0] + rt[0] * err) / den);
      double free = tup(err + norm(col) * rm1);
      ok = rm1 < rm;
      rm = max(rm, 1.1 * rm1);
      for (int i = 0; i <= l; i++) {
        auto &x = a[i];
        double len = lower(tsqrt(dot(x.n, x.n)));
        if (!(len > 0))
          throw runtime_error("row length");
        double t = tup(free + b[i] / len);
        if (t >= room[i])
          ok = false;
        rp[i] = free;
        double nf = 0;
        if (i < l) {
          int k = 0;
          for (; k < 16 && k <= i; k++)
            nf += dep[i][k] * b[i - k] +
                  gain[i][k] * (delta[i - k] + a[i - k].J * room[i - k]);
          nf = tup(nf + z0[i] * rp[i + 1 - k]);
        }
        room[i] = max(room[i], 1.1 * t);
        free = nf;
        if (!(room[i] < x.room && rm < mroom)) {

          throw runtime_error("room");
        }
      }
      if (ok)
        break;
    }
    if (!ok)
      throw runtime_error("no contraction");
#ifdef PC3461_VERTEX_CHART
    double qe = 0;
#else
    double tm = tup(m.span() + rm);
#ifdef PC3461_VERTEX
    if (!(m.a[0] > tup(m.span(1) + rm) && t.a[0] > tup(t.span(1)) &&
          t.span() < .02 && tm < (face == 0 ? 1.25 : face == 1 ? 6. : 60.)))
      throw runtime_error("vertex cap");
#else
    if (!(m.a[0] > tup(m.span(1) + rm) && tm < (face ? 6 : 1.25) &&
          tup(tm * t.span() * (face ? 2 : 1)) < 60))
      throw runtime_error("cap");
#endif
    // Enclose the analytic error of the offset on the unit disk.
    double qlo = Q.a[0] - tup(Q.span(1) + Qerr * rm);
    if (!(qlo > 0))
      throw runtime_error("Q");
    double qe = tup(.5 * (Q.e + Qerr * rm) / qlo);
#endif
    D lq;
    for (int i = 0; i < l; i++) {
      lq = lq + a[i].logq;
      qe = tup(qe + room[i] * a[i].dq);
    }
    double zlo = max(abs(last[2].a[0]), abs(last[3].a[0])) -
                 tup(last[2].span(1) + last[3].span(1));
    double ze = tup(1.5 * room[l] + 13 * tail * tail);
    if (!(zlo > 2 * ze))
      throw runtime_error("phase");
    double error = tup(qe + lq.e + 6.5 * tail + .517 * ze / (zlo - ze));
#ifdef PC3461_VERTEX_CHART
    return chart_check(m, rm, error, lq, last, zlo);
#else
    I xi(0);
    xi.e = .5;
    auto x = last[2], y = last[3];
    I X = value(x, xi), Y = value(y, xi), dX = value(x, xi, 1),
      dY = value(y, xi, 1);
    I V = X * X + Y * Y, ph = (Y * dX - X * dY) / V;
    I second = (Y * value(x, xi, 2) - X * value(y, xi, 2) -
                2 * ph * (X * dX + Y * dY)) /
               V;
    I b1 =
        (value(lq, xi, 1) + ld(Q, xi, 1) * .5 - ph / (2 * omega<I>())) / t.a[1];
    I b2 = (value(lq, xi, 2) + ld(Q, xi, 2) * .5 - second / (2 * omega<I>())) /
           (I(t.a[1]) * t.a[1]);
    tinflate(b1, tup(2 * error / t.a[1]));
    tinflate(b2, tup(8 * error / (t.a[1] * t.a[1])));
    if (!isfinite(mid(b1)) || !isfinite(mid(b2)))
      throw runtime_error("nonfinite");
    // On both C rows the coordinate log((t-1)^2/t) is unchanged
    // by the reciprocal parameter used in the vertex passage.
    if (face == 1 || face == 3) {
      I param = value(t, xi);
      I slope = param * (param - 1) * b1 / (param + 1);
      if (!(mid(slope) > tup(slope.e + 1. / 21)))
        throw runtime_error("normalized C derivative");
    }
    int sig = lower(b1) > 0 ? (mid(b1) > 0 ? 1 : -1) : 0;
    bool conv = mid(b2) > tup(b2.e + .02);
    return sig + 4 * int(conv);
#endif
  }
};
#if !defined(PC3461_VERTEX) && !defined(PC3461_VERTEX_CHART)
int main() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiny = numeric_limits<double>::min();
  assert(tiny * .5 > 0);
  int f;
  double t, r, m;
  while (cin >> f >> t >> r) {

    try {
      testing = false;
      m = initial(f, t);
      Cert p;
      p.face = f;
      p.m = m;
      p.t = t;
      p.t.a[1] = r;
      p.mesh(94);
      for (int j = 0; j < 5; j++)
        p.improve();
      for (auto &b : p.a) {
        double d = 0;
        for (auto v : b.z)
          d = max(d, v.span());
        b.room = max(1e-12, d) * 4e-6;
      }
      testing = true;
      p.eval();
      if (!(t > r && r > 0 && isfinite(m) && m > 0))
        throw runtime_error("input");
      for (auto &b : p.a)
        if (&b != &p.a.back() && !(b.alpha > 1e-5 && b.alpha < 1e5))
          throw runtime_error("normalization");
      for (auto &b : p.a)
        if (!(b.h >= 0 && b.h < 1 && isfinite(b.room)))
          throw runtime_error("mesh");
      cout << p.check() << "\n";
    } catch (exception &e) {
      cout << "fail " << e.what() << "\n";
    }
  }
  return 0;
}
#endif
#endif
