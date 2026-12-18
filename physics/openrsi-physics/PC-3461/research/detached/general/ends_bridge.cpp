// Verify the two limiting C offset derivatives approaching t=1.
// Reuse the Taylor model arithmetic, flow and inverse of tilt_offset.cpp.
// See ends_bridge.md for the cap subtraction and the weighted norms.
#define main unused_tilt_offset_entry
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#endif
#include "tilt_offset.cpp"
#if defined(__clang__)
#pragma clang diagnostic pop
#endif
#undef main

// A pair denotes the evaluations a and a+d. Use the sum norm on a,d.
template <class V> struct Delta {
  V a, d;
  Delta(double b = 0) : a(b), d(0) {}
  Delta(V b, V e) : a(b), d(e) {}
  friend Delta operator+(const Delta &x, const Delta &y) {
    return {x.a + y.a, x.d + y.d};
  }
  friend Delta operator-(const Delta &x, const Delta &y) {
    return {x.a - y.a, x.d - y.d};
  }
  friend Delta operator*(const Delta &x, const Delta &y) {
    return {x.a * y.a, (x.a + x.d) * y.d + x.d * y.a};
  }
  friend Delta operator/(const Delta &x, const Delta &y) {
    auto z = x.a / y.a;
    return {z, (x.d - z * y.d) / (y.a + y.d)};
  }
  friend Delta tsqrt(const Delta &x) {
    auto z = tsqrt(x.a);
    return {z, x.d / (z + tsqrt(x.a + x.d))};
  }
  friend double tnorm(const Delta &x) { return tup(tnorm(x.a) + tnorm(x.d)); }
  friend void tinflate(Delta &x, double b) {
    tinflate(x.a, b);
    tinflate(x.d, b);
  }
};

template <class V> Vec<V> bridge_cap(V m, V t, V &Q) {
  auto [R, p, L, h, q] = capjet(1, Delta<V>(m, V(0)), Delta<V>(V(1), t - 1));
  Q = q.a + q.d;
  // L(m,1)=1, H(m,1)=0 identically, including radial derivatives.
  return {p.a + p.d, R.a + R.d - .5 - (p.a + p.d) / 3 + (L.d - 2 * h.d) / 12,
          L.d, (h.d + L.d / 4) / omega<V>()};
}

struct Bridge : Cert {
  vector<Vec<double>> S;
  // Only proposal data. Reset p,w using the limiting pulse as seed.
  void guess(double c, double r) {
    face = 1;
    t = c;
    t.a[1] = r;
    m = initial(1, c);
    D q;
    auto z = bridge_cap(m, D(c), q);
    double tau = 5.6 - 2 * log(abs(c - 1));
    for (double s = 0; s < tau + 79.4;) {
      double peak = 0;
      for (auto &v : z)
        peak = max(peak, abs(v.a[0]));
      if (a.size() > 500 || peak > 10)
        throw runtime_error("seed");
      Block b;
      b.z = z;
      b.h = .5 / (1 + 3 * peak);
      s += b.h;
      a.push_back(b);
      z = step(z, b.h, q);
      if (s >= min(13., tau - 2)) {
        z[0] = 3.45 * exp(-s * .5) / (1 + exp(s - tau));
        z[1] = -1 / (1 + exp(s - tau));
      }
    }
    a.push_back(Block());
    S.assign(a.size(), {1, 1, 1, 1});
    for (int j = 0; j < 6; j++)
      improve_center();

    double s = 0;
    for (size_t i = 0; i + 1 < a.size(); i++) {
      auto &b = a[i];
      double eps = exp(-min(s, tau) * .5);
      double osc = min(1., abs(c - 1) / sqrt(eps));
      S[i] = {min(1., 4 * eps), 1., osc, osc};
      s += b.h;
    }
    auto &u = S[S.size() - 2][0];
    u = sqrt(u);
    for (size_t i = 0; i < a.size(); i++) {
      double d = 0;
      for (int j = 0; j < 4; j++)
        d = max(d, a[i].z[j].span() / S[i][j]);
      a[i].room = max(1e-12, d) * 1e-5;
    }
  }

  void evaluate() {
    first = bridge_cap(m, t, Q);
    Jet r(hull(m, mroom)), q;
    r.d[0] = 1;
    auto c = bridge_cap(r, Jet(hull(t)), q);
    Qerr = tnorm(q.d[0]);
    for (int j = 0; j < 4; j++) {
      first[j] = (first[j] - a[0].z[j]) / S[0][j];
      col[j] = c[j].d[0] / S[0][j];
    }
    colerr = diff(col);
    for (auto &v : col)
      v.e = 0;
    a.back().n = {1, 0, 0, 0};
    for (int i = int(a.size()) - 2; i >= 0; i--) {
      auto &b = a[i];
      Vec<Jet> y;
      Jet logq;
      for (int j = 0; j < 4; j++) {
        y[j] = hull(b.z[j], tup(b.room * S[i][j]));
        y[j].d[j] = 1;
      }
      auto z = step(y, b.h, logq);
      b.f = step(b.z, b.h, b.logq);
      b.J = 0;
      for (int j = 0; j < 4; j++) {
        logq.d[j] = logq.d[j] * S[i][j];
        b.f[j] = (b.f[j] - a[i + 1].z[j]) / S[i + 1][j];
        for (int k = 0; k < 4; k++)
          b.L[j][k] = z[j].d[k] * S[i][k] / S[i + 1][j];
        b.J += diff(b.L[j]) * diff(b.L[j]);
        for (auto &v : b.L[j])
          v.e = 0;
      }
      b.J = tup(sqrt(b.J + 1e-290));
      b.dq = norm(logq.d);
      b.project(a[i + 1]);
    }
  }

  // Unvalidated polynomial Newton step in unweighted coordinates.
  void improve_center() {
    evaluate();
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
  int verify() {
    assert(testing);
    for (size_t i = 0; i < a.size(); i++) {
      auto &b = a[i];
      if (!(b.h >= 0 && b.h < 1 && isfinite(b.room)))
        throw runtime_error("mesh");
      for (double v : S[i])
        if (!(v >= 1e-9 && v <= 1 && (i + 1 < a.size() || v == 1)))
          throw runtime_error("scale");
    }
    evaluate();
    for (size_t i = 0; i + 1 < a.size(); i++)
      if (!(a[i].alpha > 1e-5 && a[i].alpha < 1e5))
        throw runtime_error("normalization");
    return check();
  }
};

int main() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiny = numeric_limits<double>::min();
  assert(tiny * .5 > 0);
  double c, r;
  while (cin >> c >> r) {
    try {
      if (!(c > r && r > 0 && abs(1 - c) > r))
        throw runtime_error("input");
      testing = false;
      Bridge b;
      b.guess(c, r);
      testing = true;
      cout << b.verify() << "\n";
    } catch (exception &e) {
      cout << "fail " << e.what() << "\n";
    }
  }
}
