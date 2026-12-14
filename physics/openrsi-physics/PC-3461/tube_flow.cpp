// The three variables are X, the tilted volume, and m. Columns 3..8
// store ordinary quadratic coefficients, without mixed symmetry factors.
using Nine = std::array<double, 9>;
using Cols = std::array<V, 9>;
constexpr int ii[] = {0, 0, 0, 1, 1, 2}, jj[] = {0, 1, 2, 1, 2, 2};
struct Box {
  V c{}, r{}, s{};
  M b{};
  Cols a{};
  Nine h{}, w{};
  I slope;
  double t = 0;
  double k = 1;
  bool vertex = true;
  VI state() const {
    VI out{};
    for (int i = 0; i < 5; i++) {
      double rad = 0;
      for (int j = 0; j < 9; j++)
        rad += abs(a[j][i]) * h[j];
      for (int j = 0; j < 5; j++)
        rad += abs(b[j][i]) * r[j];
      out[i] = I(c[i], wide(rad));
      out[i].check();
    }
    return out;
  }
  VI tangent() const {
    VI out{};
    for (int i = 0; i < 5; i++) {
      I x = slope * a[0][i] + a[1][i];
      double rad = 0;
      for (int j = 3; j < 9; j++)
        rad += abs(a[j][i]) * w[j];
      for (int j = 0; j < 5; j++)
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
    for (int j = 0; j < 5; j++) {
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
    d0 = wide(abs(a[0]) * u.w[0] + abs(a[1]));
    for (int j = 0; j < 3; j++)
      h += abs(a[j]) * u.h[j];
    yr = wide(h);
    z = wide(abs(x) + yr);
    yd = wide(d0 + d1);
  }
};
using JT = std::array<T, 5>;
struct Acc {
  double x = 0, r = 0, d = 0, z = 0, yd = 0;
  V v{};
  Nine a{};
  void prod(const T &p, const T &q) {
    x += p.x * q.x;
    for (int j = 0; j < 5; j++)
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
    for (int i = 0; i < 5; i++)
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
    for (int j = 0; j < 5; j++)
      t.v[j] = f * v[j];
    t.r = wide(f * (r + z * 0x1p-39));
    t.d = wide(f * (d + yd * 0x1p-39));
    t.bounds(u);
    return t;
  }
};
