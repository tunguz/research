// Fixed parameter coordinates and a separate common moving frame for
// the residuals in the state and in its directional derivative.
using Four = std::array<double, 4>;
using FourCols = std::array<V, 4>;
struct Box {
  V c{}, y{}, r{}, s{};
  M b{};
  FourCols a{}, l{};
  Four h{};
  double t = 0;
  double k = 1;
  bool vertex = true;
  VI range(bool v) const {
    VI out{};
    for (int j = 0; j < 5; j++) {
      double w = 0;
      for (int i = 0; i < 4; i++)
        w += abs(v ? l[i][j] : a[i][j]) * h[i];
      for (int i = 0; i < 5; i++)
        w += abs(b[i][j]) * (v ? s[i] : r[i]);
      out[j] = I(v ? y[j] : c[j], wide(w));
      out[j].check();
    }
    return out;
  }
  VI state() const { return range(false); }
  VI tangent() const { return range(true); }
};
struct T {
  double x = 0, y = 0, r = 0, d = 0, yr = 0, dy = 0, wr = 0, z = 0, yd = 0;
  V v{};
  Four a{}, l{};
  void bounds(const Box &u) {
    double h = r, k = d;
    for (int i = 0; i < 5; i++) {
      h += abs(v[i]) * u.r[i];
      k += abs(v[i]) * u.s[i];
    }
    wr = wide(h);
    for (int i = 0; i < 4; i++) {
      h += abs(a[i]) * u.h[i];
      k += abs(l[i]) * u.h[i];
    }
    yr = wide(h);
    dy = wide(k);
    z = wide(abs(x) + yr);
    yd = wide(abs(y) + dy);
  }
};
using JT = std::array<T, 5>;
struct Acc {
  double x = 0, y = 0, r = 0, d = 0, z = 0, yd = 0;
  V v{};
  Four a{}, l{};
  void prod(const T &p, const T &q) {
    x += p.x * q.x;
    y += p.x * q.y + p.y * q.x;
    for (int i = 0; i < 5; i++)
      v[i] += p.x * q.v[i] + p.v[i] * q.x;
    for (int i = 0; i < 4; i++) {
      a[i] += p.x * q.a[i] + p.a[i] * q.x;
      l[i] += p.x * q.l[i] + p.l[i] * q.x + p.y * q.a[i] + p.a[i] * q.y;
    }
    r += abs(p.x) * q.r + abs(q.x) * p.r + p.yr * q.yr;
    d += abs(p.x) * q.d + abs(q.x) * p.d + abs(p.y) * q.wr + abs(q.y) * p.wr +
         p.dy * q.yr + p.yr * q.dy;
    z += p.z * q.z;
    yd += p.z * q.yd + p.yd * q.z;
  }
  template <class D> void add(double k, const D &p) {
    x += k * p.x;
    y += k * p.y;
    for (int i = 0; i < 5; i++)
      v[i] += k * p.v[i];
    for (int i = 0; i < 4; i++) {
      a[i] += k * p.a[i];
      l[i] += k * p.l[i];
    }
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
    t.y = f * y;
    for (int i = 0; i < 5; i++)
      t.v[i] = f * v[i];
    for (int i = 0; i < 4; i++) {
      t.a[i] = f * a[i];
      t.l[i] = f * l[i];
    }
    t.r = wide(f * (r + z * 0x1p-39));
    t.d = wide(f * (d + yd * 0x1p-39));
    t.bounds(u);
    return t;
  }
};
