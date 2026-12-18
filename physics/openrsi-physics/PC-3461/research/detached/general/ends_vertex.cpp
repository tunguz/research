// Uniform axis and terminal charts for the arbitrary-length A+ passage.
// See ends_vertex.md for the estimates and ends_vertex.py for replay.
#define PC3461_VERTEX_CHART
#include "tilt_offset.cpp"
template <class V> Vec<V> forwardV(const Vec<V> &x) {
  V nu = (tsqrt(V(5)) - 1) / 2, c = V(1.5) / (2 + nu);
  auto [a, b, d, l] = x;
  V R = 1 + c * a + nu * b + .25 * l,
    p = 1 + 1.5 * a + (2 * nu - 1) * b + d + .875 * l,
    h = 1 - c / (1 + nu) * a + b + d - .625 * l;
  return {p, R - .5 - p / 3 + (l - 1 - 2 * h) / 12, l - 1,
          (h + (l - 1) / 4) / omega<V>()};
}
template <class V> Vec<V> backV(const Vec<V> &s) {
  V nu = (tsqrt(V(5)) - 1) / 2, c = V(1.5) / (2 + nu);
  V l = 1 + s[2], r = u(s) - .5 - .25 * l, p = s[0] - 1 - .875 * l,
    h = H(s) - 1 + .625 * l;
  V a = (p - h + (2 * nu) * r) / (1.5 + c / (1 + nu) + 2 * nu * c),
    b = (r - c * a) / nu;
  return {a, b, h + c / (1 + nu) * a - b, l};
}
template <class V> Vec<V> inlet(int f, V m, V t, V &Q) {
  auto [R, p, L, h, q] = capjet(f, m, t, true);
  Q = q;
  return {p, R - .5 - p / 3 + (L - 1 - 2 * h) / 12, L - 1,
          (h + (L - 1) / 4) / omega<V>()};
}
vector<double> mesh(int f, double m, double t, double goal) {
  double q;
  auto z = inlet(f, m, t, q);
  vector<double> hs;
  for (double s = 0; s < goal;) {
    double d = 0;
    for (auto x : z)
      d = max(d, abs(x));
    double h = min(.36 / (1 + 3 * d), goal - s);
    hs.push_back(h);
    z = step(z, h, q);
    s += h;
    if (hs.size() > 500 || d > 30)
      throw runtime_error("mesh");
  }
  return hs;
}

// Component derivative norm for input max norm <= .93. Cauchy bounds
// the derivative of the analytic remainder on lines of radius .069.
double slope(const D &x) {
  double s = x.e / .069;
  for (int i = 0; i <= D::b; i++)
    for (int j = 0; j <= D::b - i; j++)
      s += (i + j) * abs(x.a[D::at(i, j)]);
  return tup(s);
}
struct Trial {
  int f;
  double T, r, dm, dt;
  // Purely numerical seeds. Check the full bidisk in trial().
  Trial(int f) : f(f) {
    double times[] = {6, 7.125, 8.5, 8.5}, m[] = {1., 2.54, 1.545, 1.545};
    T = times[f];
    auto hs = mesh(f, m[f], 0, 4);
    r = m[f];
    testing = false;
    for (int k = 0; k < 8; k++) {
      Jet mj(r), tj(0), q;
      mj.d[0] = 1;
      tj.d[1] = 1;
      auto s = inlet(f, mj, tj, q);
      for (auto h : hs)
        s = step(s, h, q);
      auto a = backV(s);
      r -= mid(a[0].v) / mid(a[0].d[0]);
      hs = mesh(f, r, 0, k >= 2 ? T : 4);
      dm = .026 / abs(mid(a[0].d[0]));
      dt = .0012 / abs(mid(a[3].d[1]));
    }
  }

  void trial() {
    auto hs = mesh(f, r, 0, T);
    testing = true;
    const double eta[] = {0x1p-19, 0x1p-21, 0x1p-17, 0x1p-19};
    assert(dm > 0 && r > tup(dm) && tup(r + dm) < (f == 0 ? 1.25 : 4));
    assert(dt > 0 && dt < .00002 && tup(eta[f] / .79) < dt);
    Poly mj(r), tj, q;
    mj.a[Poly::at(1, 0)] = dm;
    tj.a[Poly::at(0, 1)] = dt;
    Poly Q;
    auto z = backV(inlet(f, mj, tj, Q));
    Poly lq;
    for (auto h : hs) {
      assert(h > 0 && h < 1);
      // Re-enclose the propagated old error in the A+ eigenbasis.
      Vec<Jet> s;
      U e;
      for (int k = 0; k < 4; k++) {
        s[k].v.a[0] = z[k].a[Poly::at(0, 0)];
        s[k].v.e = tup(z[k].span(1));
        s[k].d[k] = 1;
        e[k].e = z[k].e;
        z[k].e = 0;
      }
      Jet jq;
      auto J = backV(step(forwardV(s), h, jq));
      z = backV(step(forwardV(z), h, q));
      tinflate(q, tnorm(dot(jq.d, e)));
      lq = lq + q;
      for (int k = 0; k < 4; k++)
        tinflate(z[k], tnorm(dot(J[k].d, e)));
    }

    Poly d1, d2;
    d1.a[D::at(1, 0)] = .026;
    d2.a[D::at(0, 1)] = .0012;
    // Allow for replacing the binary coefficients by the named decimals.
    tinflate(d1, 1e-16);
    tinflate(d2, 1e-16);
    Poly ru = z[0] - d1, rl = z[3] - d2;
    assert(tnorm(ru) < .0009 && slope(ru) < .0014);
    assert(tnorm(rl) < .000021 && slope(rl) < .000061);
    assert(max(tnorm(z[1]), tnorm(z[2])) < .0034);
    assert(max(slope(z[1]), slope(z[2])) < .00018);
    double qlo = Q.a[0] - tup(Q.span(1));
    assert(qlo > 0);
    double dq = tup(slope(lq) + .5 * slope(Q) / qlo);
    assert(dq < .028);
    printf("PASS chart %d through eta=%.10g  bounds |dru| %.4g |drL| %.4g "
           "|dlogq| %.4g\n",
           f, eta[f], slope(ru), slope(rl), dq);
  }
};
double exit0(double l) {
  double lo = -.1, hi = 0;
  for (int k = 0; k < 45; k++) {
    double m = .5 * (lo + hi);
    auto y = forwardV(Vec<double>{m, 0, 0, l});
    double q;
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
      double dh = .3 / (1 + 2 * max({abs(r), abs(l), abs(h), abs(p)}));
      y = step(y, dh, q);
      s += dh;
    }
    if (high)
      hi = m;
    else
      lo = m;
  }
  return .5 * (lo + hi);
}

constexpr double exitL = 1. / 1024, diskRadius = 31. / 8192;
T cap(int, D m, D, D &) {
  D v, w;
  v.a[D::at(1, 0)] = diskRadius;
  w.a[D::at(0, 1)] = diskRadius;
  return forwardV(T{m, v, w, exitL});
}
// Only the radial derivative is used, independent of v,w.
Vec<Jet> cap(int, Jet m, Jet, Jet &) {
  return forwardV(Vec<Jet>{m, 0, 0, exitL});
}
int chart_check(const D &m, double rm, double error, const D &lq, const T &last,
                double zlo) {
  const double scale = tup(lq.span(1));
  const double phase = tup((last[2].span(1) + last[3].span(1)) / zlo);
  const double err = tup(error + scale + .517 * phase);
  assert(tup(m.span() + rm) < .020);
  assert(tup(m.span(1) + rm) < .000057);
  assert(err < .0062);
  printf("Exit on L=1/1024, radius %g: u variation %g, offset deviation %g\n",
         diskRadius, tup(m.span(1) + rm), err);
  return 1;
}
int main() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiny = numeric_limits<double>::min();
  assert(tiny * .5 > 0);
  for (int f = 0; f < 4; f++)
    Trial(f).trial();
  testing = false;
  Cert p;
  p.face = 0;
  p.m = exit0(exitL);
  p.t = 0;
  p.mesh(94);
  for (int j = 0; j < 6; j++)
    p.improve();
  for (auto &b : p.a) {
    double d = 0;
    for (auto x : b.z)
      d = max(d, x.span());
    b.room = max(1e-12, d) * 4e-5;
  }
  p.mroom = 1e-5;
  testing = true;
  p.eval();
  for (auto &b : p.a) {
    assert(&b == &p.a.back() || (b.alpha > 1e-5 && b.alpha < 1e5));
    assert(b.h >= 0 && b.h < 1 && isfinite(b.room));
  }
  assert(p.check() == 1);
}
