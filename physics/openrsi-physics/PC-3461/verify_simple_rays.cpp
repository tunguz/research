// PC-3461. Transversality of finite J=0 face matches.
// Share rounding, axis series and first flow enclosures with the stable-cap proof.
// See SIMPLE_RAYS.md for all bounds and replay instructions.
#define PC3461_FACE_LIBRARY
#include "verify_tail_faces.cpp"

namespace finite_caps {

using Vector = J4<AD>;
struct Bounds : Abs {
  void linear(double k, const Abs &x) {
    for (int j = 0; j < 2; j++) {
      auto &v = j ? this->b : this->a;
      const auto &y = j ? x.b : x.a;
      v[0] += .5 * y[0];
      v[1] += y[1] + k * (y[2] / 4 + y[3]);
      v[2] += 2 * y[3];
      v[3] += .5 * y[3];
    }
  }
  void bilinear(double k, const Abs &x, const Abs &y) {
    term(0, 1, x, 0, y, 0);
    term(0, 1, x, 0, y, 1);
    term(1, 2. / 3, x, 1, y, 1);
    term(1, k / 2, x, 2, y, 1);
    term(1, k * k / 4, x, 2, y, 2);
    term(1, 1.5 * k, x, 0, y, 2);
    term(2, 1, x, 0, y, 2);
    term(3, 1, x, 3, y, 0);
    term(3, 1, x, 3, y, 1);
    term(3, k, x, 3, y, 2);
    term(3, 1, x, 0, y, 2);
  }
};
End integrate(const Box &u, double h, double dk = 0.) {
  double k = u.k;
  JT a[deg + 1]{};
  for (int i = 0; i < 4; i++) {
    T &z = a[0][i];
    z.x = u.c[i];
    for (int j = 0; j < 4; j++)
      z.v[j] = u.b[j][i];
    z.bounds(u.r, u.s);
  }
  for (int n = 0; n < deg; n++) {
    Acc w[9]{};
    for (int i = 0; i <= n; i++) {
      auto &r = a[i], &s = a[n - i];
      w[0].prod(r[0], s[0]);
      w[1].prod(r[0], s[1]);
      w[2].prod(r[1], s[1]);
      w[3].prod(r[2], s[1]);
      w[4].prod(r[2], s[2]);
      w[5].prod(r[0], s[2]);
      w[6].prod(r[3], s[0]);
      w[7].prod(r[3], s[1]);
      w[8].prod(r[3], s[2]);
    }
    Acc b, v, c, z;
    b.add(-.5, a[n][0]);
    b.add(1, w[0]);
    b.add(1, w[1]);
    v.add(-1, a[n][1]);
    v.add(2. / 3, w[2]);
    v.add(-k / 2, w[3]);
    v.add(-k * k / 4, w[4]);
    v.add(k / 4, a[n][2]);
    v.add(-1.5 * k, w[5]);
    v.add(-k, a[n][3]);
    c.add(-2, a[n][3]);
    c.add(-1, w[5]);
    z.add(-.5, a[n][3]);
    z.add(1, w[6]);
    z.add(1, w[7]);
    z.add(k, w[8]);
    z.add(1, w[5]);
    if (dk > 0) {
      Acc err;
      err.add(.5, w[3]);
      err.add(.25, a[n][2]);
      err.add(1.5, w[5]);
      err.add(1., a[n][3]);
      err.add((2 * abs(k) + dk) / 4, w[4]);
      v.r += dk * err.z;
      v.d += dk * err.yd;
      z.r += dk * w[8].z;
      z.d += dk * w[8].yd;
    }
    double factor = h / (n + 1);
    a[n + 1] = {b.finish(factor, u), v.finish(factor, u), c.finish(factor, u), z.finish(factor, u)};
  }
  k = up(abs(k) + dk);
  Bounds tail, all, top;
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
  Bounds e = tail;
  e.grow(1.2 * h / (deg + 1));
  for (int n = 0;; n++) {
    Bounds b = tail;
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
  End out{};
  out.rel = -1.;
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
  return out;
}
double below(I x) { return max(0., max(x.lo(), (-x).lo())); }
double above(I x) { return x.mag(); }

template <class D> J4<D> convertB(J4<D> x, bool vertex, double k) {
  auto [R, p, a, H] = x;
  D X = 2 * R - p - H / 2;
  D b = .5 / (X * X);
  return {b, 2 * R / X - 3 * b + .5, H / X / k, b * (a - double(vertex)) / k};
}

enum Verdict { NONE = 0, OUT = 1, HIT = 2 };

struct Band {
  V x{};               // center
  std::vector<V> cols; // generators
  V width() const {
    V v{};
    for (auto &col : cols)
      for (int i = 0; i < 4; i++)
        v[i] += abs(col[i]);
    for (auto &a : v)
      a = wide(a);
    return v;
  }
  V total() const {
    auto w = width();
    for (int i = 0; i < 4; i++)
      w[i] = wide(w[i] + abs(x[i]));
    return w;
  }
  VI hull() const {
    VI out;
    auto w = width();
    for (int i = 0; i < 4; i++)
      out[i] = I(x[i], w[i]);
    return out;
  }
  void box(V a) {
    for (int j = 0; j < 4; j++) {
      V w{};
      w[j] = a[j];
      cols.push_back(w);
    }
  }
  void act(const M &a, V e, const V &r, bool deriv) {
    if (cols.size() > 4096)
      throw Bad{};
    V y{};
    for (int j = 0; j < 4; j++) {
      double v = e[j];
      for (int l = 0; l < 4; l++)
        v += abs(a[l][j]) * r[l] * 0x1p-38;
      y[j] = wide(v);
    }
    auto mul = [&](V &z) {
      double w0 = z[0], w1 = z[1], w2 = z[2], w3 = z[3];
      for (int j = 0; j < 4; j++)
        z[j] = w0 * a[0][j] + w1 * a[1][j] + w2 * a[2][j] + w3 * a[3][j];
    };
    if (deriv)
      mul(x);
    for (auto &col : cols)
      mul(col);
    box(y);
  }
};
struct Flow {
  Band z, t;
  I k{1.};
  double rel = -1;
  void step(double h) {
    Box u{};
    u.c = z.x;
    u.r = z.width();
    u.s = t.total();
    u.k = k.x;
    for (int i = 0; i < 4; i++)
      u.b[i][i] = 1;
    auto v = integrate(u, h, k.r);
    z.x = v.c;
    z.act(v.b, v.e, u.r, false);
    t.act(v.b, v.d, u.s, true);
  }
};
template <class D> J4<D> terminal(J4<D> x, D k) {
  auto [b, v, c, z] = x;
  D y = (k * c * c + 2 * c + 4 * z) / 6;
  D n =
      -(30 * k * b * c * c + 24 * b * c + 48 * b * z + 3 * k * k * c * c * c + 10 * k * c * c * v +
        3 * k * c * c + 20 * c * v + 12 * k * c * z - 6 * c + 16 * v * z + 24 * z) /
      36;
  D g = -v + 2 * v * v / 3 - k * c * v / 2 - k * k * c * c / 4 + k * c / 4 - 1.5 * k * b * c -
        k * z + b * (6 * b + 4 * v);
  return {v, g, y, n};
}
int testTerminal(const Flow &w) {
  auto s = w.z.hull(), t = w.t.hull();
  auto [b, v, c, z] = s;
  I k = w.k;
  if (b.hi() > .0039 || (v + 3 * b).hi() > .19)
    return NONE;
  if (b.hi() < 0 || below(v) > 200 * sq(b).hi() || (k * c).lo() > 1.04 || (k * c).hi() < -.02)
    return OUT;
  auto [V, G, Y, N] = terminal(s, k);
  if (G.lo() > 160 * sq(b).hi() || G.hi() < 0)
    return OUT;
  I J(6.75, .75);
  if (below(N - G * J * Y / 6) > 0)
    return OUT;
  if (!(b.lo() > 0))
    return NONE;
  I h = b - .5 + v;
  VI f = {b * h, G - b * (6 * b + 4 * v), -2 * z - b * c, z * (h + k * c) + b * c};
  I K = t[0] / f[0];
  Vector m{};
  for (int i = 0; i < 4; i++)
    m[i] = AD(s[i], i ? t[i] - K * f[i] : I(0), 0, 0);
  auto [U, D, P, W] = terminal(m, AD(k));
  I F = W.u - (G * P.u + D.u * Y) * J / 6;
  double M = wide(max({above(U.u), 3 * above(D.u), above(k * m[2].u) / 32}));
  auto err = above(G * Y * 101 * M / 6);
  return below(F) > err ? HIT : NONE;
}

struct Gate {
  I b, v, ang, k;
  int j = 0, sector = 0;
  long count = 0, nt = 0, nh = 0, no = 0, maxd = 0;
  bool test() {
    Flow w;
    w.k = k;
    I c = j ? ang : 1., z = j ? .5 : ang * .5;
    w.z.x = {b.x, v.x, c.x, z.x};
    w.z.box({b.r, v.r, c.r, z.r});
    w.t.x = {1, 0, 0, 0};
    double s = sector == 0 ? 4. : sector == 1 ? 9. : 20.;
    w.t.box({0, sector == 2 ? .15625 : .25, s, s / 2});
    try {
      for (int i = 0; i < 90; i++) {
        nt++;
        int q = testTerminal(w);
        if (q == OUT) {
          no++;
          return true;
        }
        if (q == HIT) {
          nh++;
          return true;
        }
        auto x = w.z.hull();
        if (x[0].x < .00025 || x[0].r > .05 || x[1].r > .15 || x[2].r > 1.5)
          return false;
        w.step(.25);
      }
    } catch (Bad &) {
    }
    return false;
  }
  bool run(int dep = 0) {
    maxd = std::max(maxd, long(dep));
    if (++count > 3000000)
      return false;
    if (test())
      return true;
    if (dep >= 60) {
      printf("failed v=%g k=%g a=%g\n", v.x, k.x, ang.x);
      return false;
    }
    V r{b.r * 40, v.r * 10, k.r * 4, ang.r};
    int j = std::max_element(r.begin(), r.end()) - r.begin();
    I &a = j == 0 ? b : j == 1 ? v : j == 2 ? k : ang, old = a;
    double h = old.r / 2;
    assert(old.x - (old.x - h) == h && old.x + h - old.x == h && h > tiny);
    a = I(old.x - h, h);
    if (!run(dep + 1))
      return false;
    a = {old.x + h, h};
    if (!run(dep + 1))
      return false;
    a = old;
    return true;
  }
};

bool gate(const Flow &w, int n) {
  auto [b, v, c, z] = w.z.hull();
  if (n == 0) {
    if (b.lo() < .359375 || b.hi() > .390625 || v.mag() > .0625)
      return false;
  } else if (n == 1) {
    if (b.lo() < .4296875 || b.hi() > .4453125 || v.mag() > .03125)
      return false;
  } else if (b.lo() < .4375 || b.hi() > .5625 || v.mag() > .015625)
    return false;
  auto [B, V, C, Z] = w.t.hull();
  double r = below(B);
  if (!(r > tiny && V.mag() < (n == 2 ? .156 : .249) * r))
    return false;
  if (n <= 1) {
    if (above(w.k) * max(c.mag(), 2 * z.mag()) > (n ? .03124 : .1249))
      return false;
    return max(C.mag(), 2 * Z.mag()) < (n ? 8.99 : 3.99) * r * max(below(c), 2 * below(z));
  }
  I m = z / b, F = root(2 * b), H = root(1 - b / 8);
  double radius = uppernorm(F * (m + c / 4), H * c);
  if (radius * above(w.k) > .01249)
    return false;
  double lo = max(below(F * (m + c / 4)), below(H * c));
  I M = (Z - B * m) / b;
  return uppernorm(F * (M + C / 4), H * C) < 10.09 * lo * r;
}

// Later slope cannot be that of a C endpoint. State uses d=-z,
// e=(R+2x)/(3D), w=6QG/D^2, D^2=R^2+4Q with R=Q'.
bool quick(I D0, I E0, I W) {
  if (E0.lo() > 1 && D0.lo() > -.333)
    return true;
  if (D0.lo() < -.32 || E0.lo() < 0 || W.hi() > .19 || E0.hi() >= 1)
    return false;
  double d = D0.lo(), e = E0.lo(), E = E0.hi(), w = W.mag();
  if (d >= 1)
    return false;
  double A = (I(1) - I(e) / 2 - 3 * I(e) * e / 8).hi();
  for (int i = 0; i < 22; i++) {
    if (w > .24 || E >= 1)
      return false;
    double u = up(w * 1.25);
    I rate = 2 * I(d) * (I(1) - (d > 0 ? u : 0)) - A;
    if (rate.lo() > 0 && (rate * (I(1) - E) - I(1.334) * w).lo() > 0)
      return true;
    double v = (I(w) / (1 + rate / 8)).hi();
    E = (I(E) + I(1.334) * max(w, v) / 8).hi();
    w = v;
    I k = (I(.5) - u) * (1 + I(min(d, 0.))) / 8;
    d = (I(d) + k * (1 - I(d)) / (1 + k)).lo();
  }
  return false;
}
bool quickP(I R, I X, I G) {
  if (R.lo() > 0)
    return false;
  I d = root(2 + 4 * sq(R));
  return quick(-2 * R / d, 2 * (R + X) / (3 * d), G / (2 * d * d));
}

int finish(const Flow &w) {
  auto s = w.z.hull();
  auto [b, v, c, z] = s;
  if (b.hi() < 0 || (b + w.k * z).hi() < 0)
    return OUT;
  I a = .5 - v - 3 * b;
  I disc = sq(a) - 8 * b;
  if (a.lo() > 0 && disc.lo() > 0) {
    I s = 2 * b / (a + root(disc));
    I S = s;
    if (s.hi() < .49 && b.hi() < .124)
      S = 4 * b / (1 + root(1 - 8 * b));
    if (a.lo() > (I(.5) + 4.5 * S).hi() || a.hi() < (I(.5) - 1.5 * S).lo() ||
        (w.k * c + 2 * S).hi() < 0)
      return OUT;
    I c0 = w.k * c;
    I M = (S - c0 / 2 + a);
    if (M.hi() < 0 || (b + w.k * z - M * (S + c0 / 2)).lo() > 0)
      return OUT;
    I Hmin = a - .5;
    if (Hmin.lo() > 0 && (S * S + a * S - b - Hmin * Hmin / 12).hi() < 0)
      return OUT;
    if (a.lo() > .5 && S.hi() < .5) {
      I lo = 2 * b / (I(.5) + root(.25 + 10 * b));
      if ((b - .5 * lo * (1 - S) - Hmin * Hmin / 12).hi() < 0)
        return OUT;
    }
  }
  auto [V, G, Y, N] = terminal(s, w.k);
  if (G.hi() < 0 || G.lo() > 6.001 * b.hi())
    return OUT;
  if (a.lo() > 0 && b.lo() > 0) {
    I d = root(sq(a) + 4 * b);
    if (quick(a / d, (2 - a) / (3 * d), G / (d * d)))
      return OUT;
  }
  if (b.lo() > 0 && (3 * (b - .5) + v - w.k * c / 2).lo() > 0) {
    I g = G / (3 * b);
    if ((g * g * g * (1 + w.k * z / b)).lo() > 1)
      return OUT;
  }
  if (int i = testTerminal(w))
    return i;
  if (gate(w, 0))
    return 4;
  if (gate(w, 1))
    return 5;
  if (gate(w, 2))
    return 6;
  return NONE;
}
Band splitBand(Band a, int at, bool sign) {
  V extra{};
  for (int i = 0; i < 4; i++) {
    double &v = a.cols[at][i];
    v *= .5;
    auto x = I(a.x[i]) + (sign ? v : -v);
    a.x[i] = x.x;
    extra[i] = up(x.r + tiny);
  }
  a.box(extra);
  return a;
}

void recombine(Band &w, int pivot) {
  V r = w.width();
  double d = 0.;
  V a{};
  for (auto &v : w.cols) {
    d += v[pivot] * v[pivot];
    for (int k = 0; k < 4; k++)
      a[k] += v[pivot] * v[k];
  }
  if (d < 1.e-80)
    return;
  for (int k = 0; k < 4; k++)
    a[k] /= d;
  V e{}, c{};
  for (auto &v : w.cols)
    for (int k = 0; k < 4; k++)
      e[k] += (I(v[k]) - a[k] * I(v[pivot])).mag();
  double before = 0, after = 0;
  for (int k = 0; k < 4; k++) {
    c[k] = a[k] * r[pivot];
    e[k] = wide(e[k] + roundbound(abs(c[k])));
    before += r[k];
    after += abs(c[k]) + e[k];
  }
  if (after > 1.30 * before)
    return;
  w.cols.clear();
  w.cols.push_back(c);
  w.box(e);
}
double largest(Band &a, int &id) {
  double x = 0;
  for (int i = 0; i < (int)a.cols.size(); i++) {
    double w = dot(a.cols[i], a.cols[i]);
    if (w > x) {
      x = w;
      id = i;
    }
  }
  return std::sqrt(x);
}
void focus(Band &a) {
  auto r = a.width();
  double c = a.x[0];
  if (abs(c) < 1.e-60 || r[0] < .08 * abs(c) || r[0] > .72 * abs(c))
    return;
  if (std::max({abs(a.x[1]), abs(a.x[2]), abs(a.x[3])}) > 1.2 * abs(c))
    return;
  V s{}, x{};
  double d = below(I(c, r[0]));
  if (!(d > tiny))
    return;
  x[0] = 1.;
  for (int i = 1; i < 4; i++) {
    x[i] = a.x[i] / c;
    double e = above(I(a.x[i]) - I(c) * x[i]);
    for (auto &v : a.cols)
      e += above(I(v[i]) - I(v[0]) * x[i]);
    s[i] = wide(e / d);
  }
  a.cols.clear();
  a.x = x;
  a.box(s);
}

I linearForm(const Band &w, V f) {
  auto d = [&](V a) {
    I v;
    for (int i = 0; i < 4; i++)
      v = v + a[i] * I(f[i]);
    return v;
  };
  I x = d(w.x);
  double s = x.r;
  for (auto &v : w.cols)
    s += d(v).mag();
  x.r = wide(s);
  return x;
}
template <class F> Band mapBand(const Band &u, F f, VI v, bool tangent) {
  Band w;
  Vector z{};
  for (int i = 0; i < 4; i++)
    z[i] = AD(u.x[i]);
  V errors{};
  auto transform = [&](V col) {
    for (int i = 0; i < 4; i++)
      z[i] = AD(v[i], col[i], 0, 0);
    auto h = f(z, false);
    V y{};
    for (int i = 0; i < 4; i++) {
      y[i] = h[i].u.x;
      errors[i] += h[i].u.r;
    }
    return y;
  };
  if (tangent)
    w.x = transform(u.x);
  else {
    auto c = f(z, true);
    for (int i = 0; i < 4; i++) {
      w.x[i] = c[i].x.x;
      errors[i] = c[i].x.r;
    }
  }
  for (auto &col : u.cols)
    w.cols.push_back(transform(col));
  for (double &a : errors)
    a = wide(a);
  w.box(errors);
  return w;
}
Flow conversion(const Flow &w, bool vertex, I X) {
  auto v = w.z.hull();
  auto f = [&](Vector x, bool center) {
    auto [R, p, a, H] = x;
    AD m = 2 * R - p - H / 2;
    if (!center)
      m.x = X;
    AD b = .5 / (m * m);
    return Vector{b, 2 * R / m - 3 * b + .5, H / m, b * (a - double(vertex))};
  };
  return {mapBand(w.z, f, v, false), mapBand(w.t, f, v, true), I(1)};
}

I linearFull(const Band &a, const VI &v) {
  V c;
  double rem = 0;
  auto s = a.total();
  for (int j = 0; j < 4; j++) {
    c[j] = v[j].x;
    rem += s[j] * v[j].r;
  }
  auto u = linearForm(a, c);
  u.r = wide(u.r + rem);
  return u;
}
bool entered(const Flow &w) {
  if (w.rel < 0 || abs(w.z.x[0] - 1) > .06 || abs(w.z.x[1] - 1) > .1 || abs(w.z.x[2]) > .001 ||
      abs(w.z.x[3] - 1) > .06)
    return false;
  static const MI b = inverseA();
  double base = 0;
  if (w.z.hull()[2].hi() > al)
    return false;
  for (int i = 0; i < 3; i++) {
    I y = linearFull(w.z, b[i]) - b[i][0] - b[i][1] - b[i][3];
    if (y.mag() > (i ? av : au))
      return false;
    I u = linearFull(w.t, b[i]);
    if (!i)
      base = below(u);
    else if (u.mag() > as * base)
      return false;
  }
  return base > tiny && w.rel <= 2 * base;
}
I sixG(const Flow &w, I R, I P, I L, I H, bool vertex) {
  I g = 4. - L + 4 * R * P - 2 * (sq(P) + P * H + sq(H)) / 3;
  if (R.x > .62 || g.r < .00002)
    return g;
  I r(R.x), p(P.x), h(H.x);
  I s = linearFull(w.z, {4 * p, 4 * r - 2 * (2 * p + h) / 3, -1., -2 * (p + 2 * h) / 3});
  I c = 4. - double(!vertex) - 4 * r * p + 2 * (sq(p) + p * h + sq(h)) / 3;
  double d = up(4 * R.r * P.r + 2 * (sq(I(P.r)) + P.r * I(H.r) + sq(I(H.r))).hi() / 3);
  I t = c + s;
  t.r = wide(t.r + d + roundbound(abs(L.x)));
  if (t.r < g.r)
    return t;
  return g;
}

void proper(Flow &w, bool vertex, double h) {
  Box u{};
  u.vertex = vertex;
  u.c = w.z.x;
  u.r = w.z.width();
  u.s = w.t.total();
  u.k = 1;
  for (int i = 0; i < 4; i++)
    u.b[i][i] = 1;
  u.rel = w.rel;
  auto v = advance(u, h);
  w.rel = v.rel;
  w.z.x = v.c;
  w.z.act(v.b, v.e, u.r, false);
  w.t.act(v.b, v.d, u.s, true);
}

struct Check {
  long n = 0;
  int maxsteps = 2600, depthLimit = 150, counts[9] = {};
  bool allowA = true;
  double width = .016;
  bool success(int i) {
    counts[i]++;
    return true;
  }
  bool run(Flow w, int begin = 0, int depth = 0) {
    for (int i = begin; i < 360; i++) {
      if (++n > maxsteps || depth > depthLimit)
        return false;
      if (int res = finish(w))
        return success(res);
      double b = w.z.x[0];
      if (b < .0004 || b > 40 || maximum(w.t.total()) > 1.e25)
        return false;
      double m = max({abs(b), abs(w.z.x[1]), w.k.mag() * abs(w.z.x[2])});
      double tol = width;
      if (b > .33)
        focus(w.t);
      if (b > .40 && b < .60)
        tol *= .48;
      double m0 = w.z.x[1];
      bool near1 = b >= .432 && b <= .443 && abs(m0) < .037;
      bool near2 = b >= .367 && b <= .383 && abs(m0) < .071;
      if (near1)
        tol = .0026;
      if (near2)
        tol = .0066;
      V rad = w.z.width();
      if (maximum(rad) > tol) {
        int id = -1;
        double d = largest(w.z, id);
        if (id < 0)
          return false;
        if (d * 1.8 < maximum(rad) && b > .3) {
          recombine(w.z, std::max_element(rad.begin(), rad.end()) - rad.begin());
          largest(w.z, id);
        } else if (d * 12 < maximum(rad))
          return false;
        Flow other = w;
        other.z = splitBand(w.z, id, false);
        if (!run(std::move(other), i, depth + 1))
          return false;
        w.z = splitBand(w.z, id, true);
        return run(std::move(w), i, depth + 1);
      }
      w.step(m > 3 ? .0625 : m > 1.3 ? .125 : ((b > .440 && b < .469) ? .125 : .25));
    }
    return false;
  }

  bool start(Flow w, bool vertex, int begin = 0, int dep = 0) {
    for (int i = begin; i <= 140; i++) {
      if (++n > maxsteps || dep > depthLimit)
        return false;
      auto [R, p, a, H] = w.z.hull();
      I X = linearForm(w.z, {2, -1, 0, -.5});
      I L = a + double(!vertex);
      I g = sixG(w, R, p, L, H, vertex);
      if (L.hi() < 0 || quickP(R, X, g))
        return success(OUT);
      if (g.lo() > 6 || g.hi() < 0 || (p.lo() > 0 && (g * g * g * L).lo() > 27.001))
        return success(OUT);
      if (R.hi() < -1.01 && ((4 * R + X) * R).lo() > 4.51)
        return success(OUT);
      if (allowA && vertex && entered(w))
        return success(7);
      V radius = w.z.width();
      if (maximum(radius) > .044) {
        int id = -1;
        double d = largest(w.z, id);
        if (id < 0)
          return false;
        if (d * 1.6 < maximum(radius)) {
          recombine(w.z, std::max_element(radius.begin(), radius.end()) - radius.begin());
          largest(w.z, id);
        }
        Flow other = w;
        other.z = splitBand(w.z, id, false);
        if (!start(std::move(other), vertex, i, dep + 1))
          return false;
        w.z = splitBand(w.z, id, true);
        return start(std::move(w), vertex, i, dep + 1);
      }
      if (X.lo() > (p.lo() > -.25 ? .94 : 1.65) && (L.x > .15 || R.x < -.9)) {
        return run(conversion(w, vertex, X));
      }
      double m = max({abs(R.x), abs(p.x) * .6, abs(H.x) * .5});
      proper(w, vertex, m > 5 ? .03125 : m > 2.3 ? .0625 : m > 1.1 ? .125 : .25);
    }
    return false;
  }
};
Flow fromJet(const Jet &j, double x, int N) {
  auto c = initial(N, j.pair, x, AD(j.r.x, 1, 0, 0), AD(j.t.x, 0, 1, 0));
  auto v = initial(N, j.pair, x, AD(j.r, 1, 0, 0), AD(j.t, 0, 1, 0));
  Flow w;
  if (j.t.x < .002 && j.pair < 6) {
    I t(j.t.hi() / 2, j.t.hi() / 2);
    auto u = initial(N, j.pair, x, AD(j.r, 1, 0, 0), AD(t, 0, 1, 0));
    if (u[2].v.lo() > 0)
      w.rel = (u[2].w / u[2].v).mag();
    I y = u[2].v * I(j.t.x);
    if (y.r < c[2].x.r)
      c[2].x = y;
    I ur = u[2].w * j.t;
    if (ur.r < v[2].u.r)
      v[2].u = ur;
  }
  V e{}, d{}, a{}, b{};
  for (int i = 0; i < 4; i++) {
    auto h = c[i].x;
    if (i == 2 && j.t.x > .12)
      h = h - 1;
    w.z.x[i] = h.x;
    w.t.x[i] = v[i].u.x;
    auto p = v[i].u * j.r.r, q = v[i].v * j.t.r;
    a[i] = p.x;
    b[i] = q.x;
    e[i] = wide(h.r + p.r + q.r);
    d[i] = v[i].u.r;
  }
  w.z.cols.push_back(a);
  w.z.cols.push_back(b);
  w.z.box(e);
  w.t.box(d);
  return w;
}
Flow fromJet(const Jet &j) {
  double x = (j.pair == 3 || j.pair == 5) && j.r.x < .9 ? .5 : .25;
  for (;;) {
    try {
      auto u = fromJet(j, x, x > .3 ? 35 : 27);
      if (x > .07 && maximum(u.z.width()) > .06)
        throw Bad{};
      return u;
    } catch (Bad &) {
      x *= .5;
      if (x < .03)
        throw;
    }
  }
}

Flow affineInput(const Jet &j, double x, int N) {
  assert(j.pair == 0 || j.pair == 1);
  I t = I(1., up(abs(j.t.x - 1.) + j.t.r));
  auto a = initial(N, j.pair, x, AD(j.r, 1, 0, 0), AD(t, 0, 1, 0));
  auto c = initial(N, j.pair, x, I(j.r.x), I(j.t.x));
  auto v = initial(N, j.pair, x, AD(j.r, 1, 0, 0), AD(j.t, 0, 1, 0));
  auto vv = convertB(v, true, 1.);
  auto cc = convertB(c, true, 1.);
  auto aa = convertB(a, true, 1.);
  Flow w;
  w.k = j.t - 1.;
  V e{}, d{}, l{}, m{};
  for (int i = 0; i < 4; i++) {
    I h = i > 1 ? aa[i].v : cc[i], u = i > 1 ? aa[i].w : vv[i].u;
    w.z.x[i] = h.x;
    w.t.x[i] = u.x;
    I dr = i > 1 ? I(0.) : u * j.r.r, dt = i > 1 ? I(0.) : vv[i].v * j.t.r;
    l[i] = dr.x;
    m[i] = dt.x;
    e[i] = wide(h.r + dr.r + dt.r);
    d[i] = u.r;
  }
  w.z.cols.push_back(l);
  w.z.cols.push_back(m);
  w.z.box(e);
  w.t.box(d);
  return w;
}

Flow outgoing(I u, I l, I v, I r) {
  Flow w;
  MI m = eigenA();
  VI co = {u, v, r, l};
  const V dr = {0, as, as, ar * l.hi()};
  V a{}, b{};
  for (int i = 0; i < 4; i++) {
    I x = double(i != 2);
    for (int j = 0; j < 4; j++)
      x = x + m[j][i] * co[j].x;
    w.z.x[i] = x.x;
    w.t.x[i] = m[0][i].x;
    a[i] = x.r;
    b[i] = m[0][i].r;
  }
  for (int j = 0; j < 4; j++) {
    V c{}, d{};
    for (int i = 0; i < 4; i++) {
      auto z = m[j][i] * co[j].r, t = m[j][i] * dr[j];
      c[i] = z.x;
      d[i] = t.x;
      a[i] += z.r;
      b[i] += t.r;
    }
    w.z.cols.push_back(c);
    w.t.cols.push_back(d);
  }
  for (int i = 0; i < 4; i++) {
    a[i] = wide(a[i]);
    b[i] = wide(b[i]);
  }
  w.z.box(a);
  w.t.box(b);
  w.rel = ar;
  return w;
}

bool startJet(Check &p, const Jet &j) {
  if (j.pair < 2 && j.t.x > .9999)
    return p.run(affineInput(j, .25, 27));

  auto u = fromJet(j);
  return maximum(u.z.width()) < .14 && p.start(u, j.t.x <= .12);
}
struct Counts {
  long n = 0, m = 0, fail = 0, ar = 0, maxdep = 0, maxwalk = 0, reason[9] = {};
  bool process(Jet j, int depth = 0) {
    if (++ar > 1000000)
      return false;
    maxdep = std::max(maxdep, long(depth));
    double a = max(0., j.r.lo()), b = max(0., j.t.lo());
    double l = (j.pair % 2 == 0 ? a : a * b), h = (j.pair % 2 == 0 ? a * b : a);
    double g = j.pair < 4 ? l : 0, P = j.pair < 2 ? h : (j.pair >= 4 ? l : 0),
           D = j.pair >= 2 ? h : 0;
    if (g > 1.00001 || g / 2 + 3 * P / 16 + D / 48 > 1.00001)
      return true;
    double ur = j.r.r / (1 + j.r.x), vt = j.t.r / (j.t.x + .02);
    bool splitR = ur > .4 * vt;
    if (ur < .21 && vt < .55) {
      Check p;
      p.maxsteps = 1300;
      try {
        bool ok = startJet(p, j);
        if (j.pair < 2 && j.t.x > .9 && j.t.x <= .9999)
          splitR = j.r.r > j.t.r * (.13 / (1.0003 - j.t.x));
        else
          splitR = j.r.r * std::sqrt(j.t.x + .00005) > (j.pair % 2 == 0 ? .39 : 1.24) * j.t.r;
        if (ok) {
          m++;
          n += p.n;
          maxwalk = max(maxwalk, p.n);
          for (int i = 0; i < 9; i++)
            reason[i] += p.counts[i];
          return true;
        }
      } catch (Bad &) {
      }
      n += p.n;
    }
    if (depth > 72 || (splitR ? j.r.r : j.t.r) < 0x1p-47) {
      if (++fail <= 6)
        printf("FAILED %d r %.16g +- %g t %.16g +- %g\n", j.pair, j.r.x, j.r.r, j.t.x, j.t.r);
      return false;
    }
    auto u = j, v = j;
    I &x = splitR ? u.r : u.t, &y = splitR ? v.r : v.t;
    double w = x.r / 2, c = x.x;
    assert((c + w) - c == w && c - (c - w) == w && w >= 0x1p-48 && c >= 2 * w);
    x = I(c - w, w);
    y = I(c + w, w);
    return process(u, depth + 1) && process(v, depth + 1);
  }
};

struct EdgeTask {
  long n = 0, m = 0, steps = 0, maxdep = 0, cts[9]{};
  bool go(I r, I l, I a, I b, int dep = 0) {
    if (++n > 400000)
      return false;
    Check p;
    p.allowA = false;
    p.maxsteps = 1900;
    maxdep = std::max(maxdep, long(dep));
    try {
      if (p.start(outgoing(r, l, a, b), true)) {
        ++m;
        steps += p.n;

        for (int j = 0; j < 9; j++)
          cts[j] += p.counts[j];
        return true;
      }
    } catch (Bad &) {
    }
    steps += p.n;
    if (dep > 64) {
      printf("BAD r=%.15g +/-%.8g l=%.15g +/-%.8g a=%.8g +/-%.8g b=%.8g +/-%.8g\n", r.x, r.r, l.x,
             l.r, a.x, a.r, b.x, b.r);
      return false;
    }
    bool left = l.r > 0;
    double u = max(r.r, 24 * l.r);
    auto half = [](I x, int i) {
      double h = x.r * .5;
      double y = x.x + i * h;
      assert(abs(y - x.x) == h);
      return I(y, h);
    };
    if (u >= max(a.r, b.r) * .023)
      return left ? (go(r, half(l, -1), a, b, dep + 1) && go(r, half(l, 1), a, b, dep + 1))
                  : (go(half(r, -1), l, a, b, dep + 1) && go(half(r, 1), l, a, b, dep + 1));
    if (a.r >= b.r)
      return go(r, l, half(a, -1), b, dep + 1) && go(r, l, half(a, 1), b, dep + 1);
    return go(r, l, a, half(b, -1), dep + 1) && go(r, l, a, half(b, 1), dep + 1);
  }
};

struct Job {
  enum Type { GATE, EDGE, FIELD };
  Type kind;
  int index;
  bool ok = false;
  Gate gate{};
  EdgeTask edge{};
  Counts fields{};
  Jet j{};
  void run() {
    if (kind == GATE) {
      int n = index / 2;
      gate.sector = n;
      gate.j = index % 2;
      gate.ang = I(0, 1);
      gate.b = n == 0 ? I(.375, .015625) : n == 1 ? I(.4375, .0078125) : I(.4375);
      double d = n == 0 ? .0625 : n == 1 ? .03125 : .015625;
      gate.v = I(0, d);
      gate.k = I(0, n == 0 ? .125 : d);
      ok = gate.run();
    } else if (kind == EDGE) {
      int i = index;
      ok = edge.go(i == -65 ? I(-au) : I((i + .5) * au / 64, au / 128),
                   i == -65 ? I(al / 2, al / 2) : I(al), I(0, av), I(0, av));
    } else
      ok = fields.process(j);
    if (!ok)
      std::fprintf(stderr, "Failed task %d, index %d, pair %d, theta %.18g +/- %.18g\n", int(kind),
                   index, j.pair, j.t.x, j.t.r);
  }
};

int verify(int argc, char **argv) {
  checkEnvironment();
  int n = argc > 1 ? std::atoi(argv[1]) : 8;
  if (n < 1 || n > 64 || argc > 2)
    return 2;
  std::vector<Job> jobs;
  for (int i = 0; i < 6; i++)
    jobs.push_back({Job::GATE, i});
  for (int i = -65; i <= 63; i++)
    jobs.push_back({Job::EDGE, i});
  // Each radial interval starts at zero. Every angular interval
  // and every bisection is dyadic with a coverage assertion.
  double x = 1;
  int index = 0;
  for (int depth = 1; depth <= 19; depth++) {
    double next = depth == 19 ? 0 : x * .5;
    int pieces = depth <= 2 ? 64 : depth <= 5 ? 16 : 4;
    double d = (x - next) / (2 * pieces);
    for (int k = 0; k < pieces; k++) {
      I t(x - d, d);
      assert(t.x + t.r == x);
      x = t.x - t.r;
      for (int j = 0; j <= 3; j++) {
        double a = j == 1 ? 4 : j == 3 ? 32 : .5;
        Job z{Job::FIELD, index};
        z.j = Jet{j, I(a, a), t};
        jobs.push_back(z);
      }
      ++index;
    }
    assert(x == next);
  }
  assert(x == 0);
  std::atomic_size_t current{0}, done{0};
  std::vector<std::thread> pool;
  for (int t = 0; t < n; t++)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        size_t i = current++;
        if (i >= jobs.size())
          return;
        jobs[i].run();
        auto d = ++done;
        if (d % 100 == 0)
          std::fprintf(stderr, "%zu of %zu tasks complete\n", d, jobs.size());
      }
    });
  for (auto &t : pool)
    t.join();
  long axes[4]{}, cross[4]{}, calls[4]{}, all = 0, g = 0, e = 0, enters = 0;
  for (auto &t : jobs) {
    if (!t.ok)
      return 1;
    if (t.kind == Job::GATE) {
      g += t.gate.count;
      all += t.gate.nt;
    } else if (t.kind == Job::EDGE) {
      e += t.edge.m;
      all += t.edge.steps;
      assert(t.edge.cts[7] == 0);
    } else {
      int j = t.j.pair;
      axes[j] += t.fields.m;
      calls[j] += t.fields.ar;
      all += t.fields.n;
      enters += t.fields.reason[7];
      cross[j] += t.fields.reason[HIT];
    }
  }
  std::printf("PASS gates (%ld boxes visited), A+ exits (%ld accepted boxes).\n", g, e);
  for (int i = 0; i < 4; i++)
    std::printf("PASS pair %d, %d sectors, %ld axis boxes visited, %ld propagated, %ld direct "
                "tangent tests.\n",
                i, index, calls[i], axes[i], cross[i]);
  std::printf("PASS A-C and B-C (%ld vertex entrances, %ld trial steps).\n", enters, all);
  return 0;
}
} // namespace finite_caps
int main(int argc, char **argv) { return finite_caps::verify(argc, argv); }
