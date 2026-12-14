// Six-variable vertex entrance proof. Derived from ratio_flow.source(10).
// See VERTEX_FLOW.md for the domain, scaling and arithmetic.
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
using V = std::array<double, 6>;
using M = std::array<V, 6>;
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
using VI = std::array<I, 6>;
using MI = std::array<VI, 6>;
double norm(const V &x) {
  double s = 0;
  for (double u : x)
    s += u * u;
  return std::sqrt(s);
}
double dot(const V &x, const V &y) {
  double s = 0;
  for (int i = 0; i < 6; i++)
    s += x[i] * y[i];
  return s;
}
double maximum(const V &x) { return *std::max_element(x.begin(), x.end()); }
MI invert(const M &m) {
  MI x{};
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      x[i][j] = m[j][i];
  MI y{};
  for (int i = 0; i < 6; i++)
    y[i][i] = 1.;
  for (int i = 0; i < 6; i++) {
    int q = i;
    for (int j = i + 1; j < 6; j++)
      if (abs(x[j][i].x) > abs(x[q][i].x))
        q = j;
    std::swap(x[i], x[q]);
    std::swap(y[i], y[q]);
    I a = inv(x[i][i]);
    for (int k = 0; k < 6; k++) {
      x[i][k] = x[i][k] * a;
      y[i][k] = y[i][k] * a;
    }
    for (int j = 0; j < 6; j++)
      if (j != i) {
        a = x[j][i];
        for (int k = 0; k < 6; k++) {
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
// M, lambda, r, followed by their six quadratic monomials.
using Nine = std::array<double, 9>;
using Cols = std::array<V, 9>;
constexpr int ii[] = {0, 0, 0, 1, 1, 2}, jj[] = {0, 1, 2, 1, 2, 2};
struct Box {
  V c{}, r{}, s{};
  M b{};
  Cols a{};
  Nine h{}, w{};
  I slope,dlambda,drad,weight,ratio,growth;
  double t = 0;
  double k = 1;
  bool vertex = true;
  VI state() const {
    VI out{};
    for (int i = 0; i < 6; i++) {
      double rad = 0;
      for (int j = 0; j < 9; j++)
        rad += abs(a[j][i]) * h[j];
      for (int j = 0; j < 6; j++)
        rad += abs(b[j][i]) * r[j];
      out[i] = I(c[i], wide(rad));
      out[i].check();
    }
    return out;
  }
  VI tangent() const {
    VI out{};
    for (int i = 0; i < 6; i++) {
      I x = slope*a[0][i]+dlambda*a[1][i]+drad*a[2][i];
      double rad = 0;
      for (int j = 3; j < 9; j++)
        rad += abs(a[j][i]) * w[j];
      for (int j = 0; j < 6; j++)
        rad += abs(b[j][i]) * s[j];
      out[i] = I(x.x, wide(x.r + rad));
      out[i].check();
    }
    return out;
  }
};
struct T {
  double x = 0, r = 0, d = 0, yr = 0, wr = 0, ql = 0, d0 = 0, d1 = 0, z = 0,
         yd = 0;
  V v{};
  Nine a{};
  void bounds(const Box &u) {
    double h = r, k = d;
    for (int j = 0; j < 6; j++) {
      h += abs(v[j]) * u.r[j];
      k += abs(v[j]) * u.s[j];
    }
    wr = wide(h);
    for (int j = 3; j < 9; j++) {
      h += abs(a[j]) * u.h[j];
      k += abs(a[j]) * u.w[j];
    }
    ql = wide(h);
    d1 = wide(k);
    d0 = wide(abs(a[0])*u.w[0]+abs(a[1])*u.w[1]+abs(a[2])*u.w[2]);
    for (int j = 0; j < 3; j++)
      h += abs(a[j]) * u.h[j];
    yr = wide(h);
    z = wide(abs(x) + yr);
    yd = wide(d0 + d1);
  }
};
using JT = std::array<T, 6>;
struct Acc {
  double x = 0, r = 0, d = 0, z = 0, yd = 0;
  V v{};
  Nine a{};
  void prod(const T &p, const T &q) {
    x += p.x * q.x;
    for (int j = 0; j < 6; j++)
      v[j] += p.x * q.v[j] + q.x * p.v[j];
    for (int j = 0; j < 9; j++)
      a[j] += p.x * q.a[j] + p.a[j] * q.x;
    for (int j = 0; j < 6; j++) {
      int i = ii[j], k = jj[j];
      a[3 + j] += p.a[i] * q.a[k] + (i == k ? 0 : p.a[k] * q.a[i]);
    }
    r += abs(p.x) * q.r + abs(q.x) * p.r + p.yr * q.ql + p.ql * q.yr;
    d += abs(p.x) * q.d + abs(q.x) * p.d + p.d0 * q.ql + q.d0 * p.ql +
         p.d1 * q.yr + p.yr * q.d1;
    z += p.z * q.z;
    yd += p.z * q.yd + p.yd * q.z;
  }
  template <class D> void add(double k, const D &p) {
    x += k * p.x;
    for (int i = 0; i < 6; i++)
      v[i] += k * p.v[i];
    for (int i = 0; i < 9; i++)
      a[i] += k * p.a[i];
    r += abs(k) * p.r;
    d += abs(k) * p.d;
    z += abs(k) * p.z;
    yd += abs(k) * p.yd;
  }
  void add(double k) {
    x += k;
    z += abs(k);
  }
  T finish(double f, const Box &u) const {
    T t;
    t.x = f * x;
    for (int j = 0; j < 9; j++)
      t.a[j] = f * a[j];
    for (int j = 0; j < 6; j++)
      t.v[j] = f * v[j];
    t.r = wide(f * (r + z * 0x1p-44));
    t.d = wide(f * (d + yd * 0x1p-44));
    t.bounds(u);
    return t;
  }
};
// Componentwise nonnegative bounds for both series tails.
struct Abs {
  V a{}, b{};
  void add(const JT &x) {
    for (int i = 0; i < 6; i++) {
      a[i] += x[i].z;
      b[i] += x[i].yd;
    }
  }
  void add(const Abs &x) {
    for (int i = 0; i < 6; i++) {
      a[i] += x.a[i];
      b[i] += x.b[i];
    }
  }
  void grow(double f) {
    for (int i = 0; i < 6; i++) {
      a[i] = wide(a[i] * f);
      b[i] = wide(b[i] * f);
    }
  }
  bool dominates(const Abs &v) const {
    for (int i = 0; i < 6; i++)
      if (!(a[i] >= v.a[i] && b[i] >= v.b[i]))
        return false;
    return true;
  }
  template <class X, class Y> void term(int i, double f, const X &x, int p, const Y &y, int q) {
    a[i] += f * (x.a[p] * y.a[q]);
    b[i] += f * (x.a[p] * y.b[q] + x.b[p] * y.a[q]);
  }
  void bilinear(double,const Abs &x,const Abs &y){
    term(0,1,x,0,y,0);
    term(1,1,x,1,y,2);
    term(2,1,x,0,y,2);
    term(3,1,x,3,y,4);
    term(3,3,x,3,y,2);
    term(4,1,x,0,y,4);
    term(4,1,x,4,y,4);
    term(4,3,x,4,y,2);
    term(4,3,x,2,y,2);
    term(5,3,x,5,y,2);
    term(5,2,x,5,y,4);
  }
  void linear(double,const Abs &x){
    a[0]+=1.5*x.a[1];
    b[0]+=1.5*x.b[1];
    a[2]+=1*x.a[1];
    b[2]+=1*x.b[1];
    a[2]+=0.5*x.a[3];
    b[2]+=0.5*x.b[3];
  }
};
constexpr int deg = 12;
struct End {
  V c,e,d; Cols a;
  M b;
  double rel,hint;
};
// Physical state in the order R, G, a, L, p, J. Step length h.
End rawstep(const Box &u, double h) {
  double k = u.k;
  assert(u.k == 1 && u.vertex );
  JT a[deg + 1]{};
  for (int i = 0; i < 6; i++) {
    T &z = a[0][i];
    z.x = u.c[i];
    for (int j = 0; j < 6; j++)
      z.v[j] = u.b[j][i];

    for(int j=0;j<9;j++){z.a[j]=u.a[j][i];}
    z.bounds(u);
  }
  for (int n = 0; n < deg; n++) {
    Acc x[11]{},v[6]{};
    for(int j=0;j<=n;j++) {
      auto &b=a[j], &c=a[n-j];
      x[0].prod(b[0],c[0]);
      x[1].prod(b[1],c[2]);
      x[2].prod(b[0],c[2]);
      x[3].prod(b[3],c[4]);
      x[4].prod(b[3],c[2]);
      x[5].prod(b[0],c[4]);
      x[6].prod(b[4],c[4]);
      x[7].prod(b[4],c[2]);
      x[8].prod(b[2],c[2]);
      x[9].prod(b[5],c[2]);
      x[10].prod(b[5],c[4]);
    }
    if(n==0){v[0].add(-.5);v[2].add(-1.);}
    v[0].add(1.5,a[n][1]);
    v[2].add(1,a[n][1]);
    v[2].add(0.5,a[n][3]);
    v[0].add(-1,x[0]);
    v[1].add(1,x[1]);
    v[2].add(-1,x[2]);
    v[3].add(1,x[3]);
    v[3].add(-3,x[4]);
    v[4].add(1,x[5]);
    v[4].add(-1,x[6]);
    v[4].add(3,x[7]);
    v[4].add(-3,x[8]);
    v[5].add(3,x[9]);
    v[5].add(-2,x[10]);
    for(int i=0;i<6;i++)a[n+1][i]=v[i].finish(h/(n+1),u);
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
  for (int i = 0; i < 6; i++) {
    Acc v;
    for (int j = 0; j <= deg; j++)
      v.add(1., a[j][i]);
    T b = v.finish(1., u);
    out.c[i]=b.x;
    for(int j=0;j<9;j++){out.a[j][i]=b.a[j];}
    for (int j = 0; j < 6; j++)
      out.b[j][i] = b.v[j];
    out.e[i] = up(b.r + e.a[i]);
    out.d[i] = up(b.d + e.b[i]);
    if (!(out.e[i] < 1.e10 && out.d[i] < 1.e10))
      throw Bad{};
  }
  // Bound the variation and the upper endpoint of the integral of H.
  out.rel = wide(h*(e.b[4]+3*e.b[2])); out.hint=wide(h*(e.a[4]+3*e.a[2]));
  for(int j=0;j<=deg;j++){
    Acc f;
    f.add(1.,a[j][4]); f.add(-3.,a[j][2]);
    T hh=f.finish(h/(j+1),u);
    out.rel=wide(out.rel+hh.yd);
    out.hint=wide(out.hint+(j==0?std::max(0.,hh.x+hh.yr):hh.z));
  }

  return out;
}
// Frame selection affects efficiency only. The inclusion proof uses
// interval inversion of the selected numerical matrix in frame().
void chooseFrame(M &b) {
  M q{};
  for (int i = 0; i < 6; i++) {
    double l = norm(b[i]);
    if (!(l > 1.e-50 && l < 1.e30))
      throw Bad{};
    for (auto &v : b[i])
      v /= l;
    V w = b[i];
    for (int j = 0; j < i; j++) {
      double a = dot(w, q[j]);
      for (int k = 0; k < 6; k++)
        w[k] -= a * q[j][k];
      if (j == 0 && i > 2 && abs(a) > .35)
        b[i] = w;
    }
    l = norm(w);
    if (!(l > 1.e-10))
      throw Bad{};
    for (int j = 0; j < 6; j++)
      q[i][j] = w[j] / l;
    if (l < .8)
      b[i] = q[i];
    l = norm(b[i]);
    for (auto &v : b[i])
      v /= l;
  }
}
struct Drop {};
struct Ring {
  const Box &u;
  T point(I x) const {
    T w{};
    w.x = x.x;
    w.r = x.r;
    w.bounds(u);
    return w;
  }
  T plus(const T &x, const T &y, double b = 1.) const {
    Acc v;
    v.add(1., x);
    v.add(b, y);
    return v.finish(1., u);
  }
  T mul(const T &x, const T &y) const {
    Acc v;
    v.prod(x, y);
    return v.finish(1., u);
  }
  T scale(const T &x, double a) const {
    Acc v;
    v.add(a, x);
    return v.finish(1., u);
  }
  T pow(const T &v, double k = -1.) const {
    auto f = [&](I x) { return k == -1. ? inv(x) : root(x); };
    I c = v.x, lo = I(v.x, v.yr).lo();
    if (lo.x <= 0)
      throw Bad{};
    I A = f(c), B = A * k / c, C = B * ((k - 1) * .5) / c;
    T d = v;
    d.x = 0;
    d.bounds(u);
    T r = plus(point(A), mul(d, plus(point(B), mul(d, point(C)))));
    double e = (f(lo) * k * (k - 1) * (k - 2) / (6 * lo * lo * lo)).mag() *
               v.yr * v.yr;
    r.r = wide(r.r + e * v.yr);
    r.d = wide(r.d + 3 * e * v.yd);
    r.bounds(u);
    return r;
  }
  void grow(T &x, double r) const {
    x.r = wide(x.r + r);
    x.d = wide(x.d + 4096 * r);
    x.bounds(u);
  }
};
int which,expon;
// Axis jets as in VERTEX_FLOW.md. For which=0 the large jet is D.
// For which=1 it is P. The scaled adjoint is b/r.
Box seed(I major, I lam, I rad,int N,double x) {
  Box u{};
  double rmax=std::ldexp(1.,-expon);
  // Radial velocity bound at the original outer radius.
  double loss=which ? (1+2.5*(2+1.5*expon))*.5 : 2.;
  u.weight=std::ldexp(1.,-expon/4);
  u.slope=-major;
  u.dlambda=which?I(2.5,2.5):I(0.,.75); if(which && lam.hi()<=.25)u.dlambda=I(.5,.5)*22*lam.hi();
  u.drad=I(0.,loss*rmax);
  u.h={major.r,lam.r,rad.r};
  u.w={u.slope.mag(),u.dlambda.mag(),u.drad.mag()};
  for(int i=0;i<6;i++){
    int a=ii[i],b=jj[i];
    u.h[i+3]=up(u.h[a]*u.h[b]);
    u.w[i+3]=up(u.h[a]*u.w[b]+u.h[b]*u.w[a]);
  }
  Ring R{u};
  auto input=[&](I a,int k){T t{}; t.x=a.x;t.a[k]=1;t.bounds(u);return t;};
  T one=R.point(1),M=input(major,0),q0=input(lam,1),r=input(rad,2),q1=R.plus(one,q0,-1);
  T G=R.mul(r,q0), P=which?M:R.mul(r,q1), D=which?R.mul(r,q1):M;
  T g[36]{}, q[36]{}, y[36]{}, w[36]{};
  assert(N >= 12 && N <= 30);
  T z = R.plus(one, G, -1);
  g[0] = G;
  g[1] = R.scale(R.plus(P, R.mul(G, z), -2), x);
  y[0] = R.plus(D, R.mul(z, R.plus(P, G, -1)), -2);
  q[0] = one;
  q[1] = R.scale(R.plus(R.scale(G, 3), one, -1), x);
  for (int n = 0; n <= N; n++) {
    if (n) {
      Acc v;
      for (int j = 0; j < n; j++)
        v.prod(g[j], w[n - 1 - j]);
      y[n] = v.finish(x / n, u);
    }
    g[n + 2] = R.scale(y[n], x * x / ((n + 1) * (n + 2)));
    q[n + 2] = R.scale(g[n + 1], 6 * x / ((n + 2) * (n + 3)));
    Acc v;
    v.add(-10., y[n]);
    for (int j = 1; j <= n; j++)
      v.add(-(n + 3 + 2 * j), R.mul(q[j], w[n - j]));
    w[n] = v.finish(1. / (n + 3), u);
  }
  q[N + 3] = R.scale(g[N + 2], 6 * x / ((N + 3) * (N + 4)));
  Acc gs, ds, qs, rs, ys, ws;
  for (int n = 0; n <= N + 3; n++) {
    if (n <= N) {
      ys.add(1., y[n]);
      ws.add(1., w[n]);
    }
    if (n <= N + 2) {
      gs.add(1., g[n]);
      ds.add(n, g[n]);
    }
    qs.add(1., q[n]);
    rs.add(n + 1, q[n]);
  }
  auto wt = [](const T &v) { return wide(v.z + v.yd / 4096); };
  double A = 1., Qsum = 0, Gsum = 0, Wsum = 0, Rem1 = 0, Rem2 = 0;
  for (int j = 0; j <= N + 2; j++)
    Gsum += wt(g[j]);
  for (int j = 1; j <= N + 3; j++)
    Qsum += wt(q[j]) * (1. + 2. * j / (N + 4));
  for (int j = 0; j <= N; j++) {
    Wsum += wt(w[N - j]);
    Rem1 += wt(g[j]) * Wsum;
    int k = j + 1;
    Rem2 += wt(q[k]) * (1. + 2. * k / (N + 4)) * Wsum;
  }
  for (int j = N + 1; j <= N + 2; j++)
    Rem1 += wt(g[j]) * Wsum;
  for (int j = N + 2; j <= N + 3; j++)
    Rem2 += wt(q[j]) * (1. + 2. * j / (N + 4)) * Wsum;
  if (!(Qsum < .96))
    throw Bad{};
  double wtW =
      wide((Rem2 + 10 * x * A * Rem1 / (N + 1) / (N + 4)) / (1. - Qsum) * 2);
  double gt, qt, yt;
  for (int it = 0;; it++) {
    yt = wide(x * A * (Rem1 + Gsum * wtW) / (N + 1) * 1.2);
    gt = wide(yt * x * x / ((N + 2) * (N + 3)));
    qt = wide(6 * x * A * gt / ((N + 4) * (N + 5)));
    double yt1 =
        wide(x * A * (Rem1 + Gsum * wtW + gt * (Wsum + wtW)) / (N + 1));
    double wt1 =
        wide(Rem2 + 10 * yt / (N + 4) + Qsum * wtW + 3 * qt * (Wsum + wtW));
    if (yt >= yt1 && wtW >= wt1)
      break;
    if (it > 10 || !(wtW < 1.e10))
      throw Bad{};
    wtW = wt1 * 1.5;
  }

  T mG = gs.finish(1., u), F = ds.finish(1. / x, u), Q = qs.finish(x, u),
    Qx = rs.finish(1., u), Y = ys.finish(1., u), W = ws.finish(1., u);
  R.grow(mG, gt);
  R.grow(F, wide((N + 3) * gt / x));
  R.grow(Q, wide(x * qt));
  R.grow(Qx, wide((N + 5) * qt));
  R.grow(Y, yt);
  R.grow(W, wtW);
  auto mul = [&](const T &x0, const T &x1) { return R.mul(x0, x1); };
  T gp = mul(q0,P), gd=mul(q0,D), pd=mul(q1,M), bt[36]{};
  bt[0] = gp;
  bt[1] = R.scale(R.plus(mul(R.plus(R.scale(G,2),one,-1),gp),gd),2*x);
  T coeff = R.plus(P,mul(z,R.plus(one,G,-4)));
  bt[2] = R.scale(R.plus(R.plus(pd,mul(z,gd),-4),mul(coeff,gp),2),x*x*.5);
  for (int n = 0; n <= N; ++n) {
    Acc v;
    for (int j = 0; j <= n; ++j)
      v.prod(w[j], bt[n-j]);
    bt[n+3] = R.scale(v.finish(x*x*x/((n+1)*(n+2)*(n+3)),u),-1);
  }
  Acc bs, bfs;
  double sb = 0, rem = 0;
  for (int n = 0; n <= N+3; ++n) {
    bs.add(1.,bt[n]);
    bfs.add(n,bt[n]);
    sb += wt(bt[n]);
    for (int j = max(0,N+1-n); j <= N; ++j)
      rem += wt(bt[n])*wt(w[j]);
  }
  T bv = bs.finish(1.,u), bf = bfs.finish(1./x,u);
  I mw = wide(Wsum+wtW), residual = wide(rem+wtW*sb);
  I den = I((N+2)*(N+3)*(N+4))-x*x*x*mw;
  if (den.lo() <= 0)
    throw Bad{};
  I rb = x*x*x*residual/den;
  I rbf = x*x*(residual+mw*rb)/((N+2)*(N+3));
  R.grow(bv,rb.hi());
  R.grow(bf,rbf.hi());
  T iG = R.pow(mG), ib = R.pow(bv), H = R.pow(R.scale(Q,.5),.5);
  T ratio=mul(bv,mul(iG,iG)), L=mul(r,ratio);
  double ll=I(ratio.x,ratio.yr).lo();
  if(ll<=0)throw Bad{};
  u.growth=I((u.weight*(loss+I(ratio.yd)/ll)).hi());
  u.ratio=I(root(root(I(I(ratio.x,ratio.yr).hi()))).hi());
  T J = R.scale(mul(mul(q0,pd),mul(mG,mul(ib,ib))),2);
  T a0 = mul(F,iG), a1 = mul(bf,ib);
  T p=mul(H,R.plus(a0,a1));
  JT state = {mul(R.scale(Qx,.25), R.pow(H)), mG, mul(H,a0), L, p, J};
  for (int i = 0; i < 6; i++) {
    auto &out = state[i];
    u.c[i] = out.x;
    u.r[i] = out.r;
    u.s[i] = out.d;
    u.b[i][i] = 1;
    for (int j = 0; j < 9; j++)
      u.a[j][i] = out.a[j];
  }
  return u;
}
// Rotate homogeneous error columns only. The polynomial stays in the input basis.
Box advance(Box u, double h);
void frame(Box &u, const M &prop, const V &e, const V &f) {
  M q = prop;
  chooseFrame(q);
  MI a = invert(q);
  V r{}, s{};
  for (int i = 0; i < 6; i++) {
    double x = 0, y = 0;
    for (int j = 0; j < 6; j++) {
      x += a[i][j].mag() * e[j];
      y += a[i][j].mag() * f[j];
      I t = 0;
      for (int k = 0; k < 6; k++)
        t = t + a[i][k] * prop[j][k];
      x += t.mag() * u.r[j];
      y += t.mag() * u.s[j];
    }
    r[i] = wide(x);
    s[i] = wide(y);
  }
  u.r = r;
  u.s = s;
  u.b = q;
}
Box advance(Box u, double h) {
  End e = rawstep(u, h);
  I d=1-I(e.hint)/64; for(int k=0;k<4;k++){if(d.lo()<=0)throw Bad{};d=d*d;}
  if(d.lo()<=0)throw Bad{};
  u.ratio=I((u.ratio/d).hi());
  u.growth=I((u.growth+u.weight*e.rel).hi());
  u.c = e.c;

  u.a = e.a;

  frame(u, e.b, e.e, e.d);
  u.t += h;
  return u;
}
void clip(const Box &u) {
  auto [r,g,a,l,p,j]=u.state();
  if(r.hi() < -1 || g.lo()>=1 || g.hi()<=0 || p.hi()<0 || l.hi()<=0 || j.hi()<=0 ||
     (8*g*g*g*l).lo()>1)throw Drop{};
  if((r+a/2).hi()<0 && (2*sq(r+a/2)-g).lo()>0)throw Drop{};
}
long cells=0,excluded=0,proved=0,steps=0,fails=0;
int depth=0;
// Test the invariant cone in eigen-coordinates at A+.
bool testA(const Box &b){
  auto y=b.state(),f=b.tangent();
  VI a={y[0],y[4],y[3],y[4]-3*y[2],y[5],y[1]};
  VI t={f[0],f[4],f[3],f[4]-3*f[2],f[5],f[1]};

  if(a[2].hi()>1./256||a[4].hi()>1./2048||abs(a[0].x-1)>.12)return false;
  static const I s=root(I(5));
  static const VI mat[3]={
    {s/15+I(1)/3,I(1)/6+s/10,-s/6-I(1)/3,-s/10-I(1)/6,0},
    {.5+3*s/10,-.25-s/20,.25,s/20+.25,0},
    {-1,.5,.125,.5,0}};
  I der[3]{};
  for(int k=0;k<3;k++){
    I y=0;
    for(int i=0;i<4;i++){
      y=y+mat[k][i]*(a[i]-double(i!=2));
      der[k]=der[k]+mat[k][i]*t[i];
    }
    if(y.mag()>(k?1./512:1./16))return false;
  }
  double d=max(der[0].lo(),(-der[0]).lo());
  return d>0&&der[1].mag()<=d/16&&der[2].mag()<=d/16&&
         t[4].mag()<=d/512&&(b.growth*b.ratio*4).hi()<=2*d;
}
bool cover(I M,I lam,I rad,int lev=0){
  depth=max(depth,lev); ++cells;
  int k=0;
  try{
    Box b=seed(M,lam,rad,26,which?.3125:.5);
    for(;k<215;k++){
      ++steps;
      clip(b);
      if(testA(b)){++proved;return true;}
      if(maximum(b.r)>.12||maximum(b.s)>1.e6)break;
      double v=std::max({abs(b.c[0]),abs(b.c[2]),abs(b.c[4])});
      b=advance(b,v>8?.015625:v>3?.03125:v>1.5?.0625:.125);
    }
  }catch(Drop&){++excluded;return true;}catch(Bad&){}
  if(lev>=38||cells>80000){
    if(!fails++)printf("FAIL %.9g %.6g %.9g %.6g %.9g %.6g k%d ",M.x,M.r,lam.x,lam.r,rad.x,rad.r,k);
    return false;
  }
  double maxr=std::max(M.r,std::max(lam.r*.0625,rad.r*8));
  I *p=M.r==maxr?&M:lam.r*.0625==maxr?&lam:&rad;
  double center=p->x;
  p->r*=.5;
  for(int d:{-1,1}){
    p->x=center+d*p->r;
    assert(p->x-center==d*p->r);
    if(!cover(M,lam,rad,lev+1))return false;
  }
  return true;
}
int main(int argc,char**argv){
  assert(std::fegetround()==FE_TONEAREST);
  volatile double half=std::numeric_limits<double>::min()/2;
  assert(half>0&&half+half==std::numeric_limits<double>::min());
  if(argc!=5)return 2;
  which=std::atoi(argv[1]);expon=std::atoi(argv[2]);int j=std::atoi(argv[3]),i=std::atoi(argv[4]); if(i<0||i>=16)return 2;
  if(which<0||which>1||expon!=24||j<(which?2598:1578)||j>=(which?2606:1586))return 2;
  double x=std::ldexp(1.,-1-expon);
  bool ok=cover(I((j+.5)/1024,1./2048),I((i+.5)/16,1./32),I(x,x));
  printf("cells %ld good %ld excluded %ld steps %ld depth %d\n",cells,proved,excluded,steps,depth);
  return !ok;
}
