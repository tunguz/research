// Exploratory finite-cut test only. See finite_probe.md. Compiles via
// finite_probe.py.
#define main censusMain
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#include "../../census.cpp"
#pragma clang diagnostic pop
#undef main

// A first variation or a first variation with its quadratic source.
template <int n, bool second = false> struct Dual {
  DD x, dx[n]{}, q{};
  Dual(double x = 0) : x(x) {}
  Dual(DD x) : x(x) {}
  Dual(DD x, int i, DD dx) : x(x) { this->dx[i] = dx; }
  friend Dual operator+(Dual a, const Dual &b) {
    a.x += b.x;
    for (int i = 0; i < n; i++)
      a.dx[i] += b.dx[i];
    if (second)
      a.q += b.q;
    return a;
  }
  Dual operator-() const {
    Dual a(-x);
    for (int i = 0; i < n; i++)
      a.dx[i] = -dx[i];
    if (second)
      a.q = -q;
    return a;
  }
  friend Dual operator-(Dual a, const Dual &b) { return a + (-b); }
  friend Dual operator*(const Dual &a, const Dual &b) {
    Dual out(a.x * b.x);
    for (int i = 0; i < n; i++)
      out.dx[i] = a.dx[i] * b.x + a.x * b.dx[i];
    if (second)
      out.q = a.q * b.x + a.x * b.q + 2 * a.dx[0] * b.dx[0];
    return out;
  }
  friend Dual operator/(const Dual &a, const Dual &b) {
    Dual out(a.x / b.x);
    for (int i = 0; i < n; i++)
      out.dx[i] = (a.dx[i] - out.x * b.dx[i]) / b.x;
    if (second)
      out.q = (a.q - out.x * b.q - 2 * out.dx[0] * b.dx[0]) / b.x;
    return out;
  }
  friend Dual log(const Dual &a) {
    Dual out(log(double(a.x)));
    for (int i = 0; i < n; i++)
      out.dx[i] = a.dx[i] / a.x;
    if (second)
      out.q = a.q / a.x - out.dx[0] * out.dx[0];
    return out;
  }
};
template <class R> struct Radial {
  R g, p, y, w, r, q;
  static Radial axis(R g, R P, R d) {
    R y = d - 2 * (1 - g) * (P - g);
    return {g, P - 2 * g * (1 - g), y, -10 * y / 3, 0, 1};
  }
  // Fixed affine coordinate, Taylor expansion with a regular axis startup.
  template <int N> Radial step(R h, bool initial) const {
    Radial a[N + 1];
    a[0] = *this;
    for (int i = 0; i < N; i++) {
      R yw = 0, wr = 0;
      for (int j = (initial ? 1 : 0); j <= i; j++) {
        auto &b = a[j];
        auto &c = a[i - j];
        wr = wr + (b.q * 3 + a[j + 1].r * (i - j)) * c.w;
        yw = yw + b.g * c.w;
      }
      auto &b = a[i];
      auto &c = a[i + 1];
      if (initial) {
        b.w = (-10 * b.y - wr) / (i + 3);
        yw = yw + a[0].g * b.w;
      } else
        c.w = (-10 * b.y - wr) / ((i + 1) * r);
      c.g = b.p / (i + 1);
      c.p = b.y / (i + 1);
      c.y = yw / (i + 1);
      c.r = b.q / (i + 1);
      c.q = (6 * b.g - (i ? 0 : 2)) / (i + 1);
    }
    Radial z = a[N];
    for (int i = N; i-- > 0;) {
      auto &b = a[i];
      z = {b.g + h * z.g, b.p + h * z.p, b.y + h * z.y,
           b.w + h * z.w, b.r + h * z.r, b.q + h * z.q};
    }
    return z;
  }
  array<R, 6> action() const {
    R P = q * p + r * y - r * p * p / g + 2 * g * (1 - g), L = P / g;
    R dP = 2 * g * p + 2 * q * y + r * g * w - q * p * p / g -
           2 * r * p * y / g + r * p * p * p / (g * g);
    R E = log(g), U = log(g * g * P), dE = L * p / g;
    return {r / L, U, E, q - r * (dP / P - p / g), L * dP / P + 2 * dE, dE};
  }
};
template <int N, class R>
auto go(R g, R p, R d, DD end, double spacing,
        vector<array<R, 6>> *early = nullptr) {
  DD x = .0625, next = 1;
  auto y = Radial<R>::axis(g, p, d).template step<N>(x, true);
  for (int i = 0; x < end; i++) {
    DD a = sqrt(double(y.r.x)), aa = a * a;
    if (i > 4000 || !(a > 0))
      throw 1;
    DD h = min(end - x, a * spacing / (1 + abs(y.q.x / a)));
    if (early && next <= 1e6)
      h = min(h, next - x);
    // Rescale derivatives by frozen sqrt(Q) to avoid loss of high
    // Taylor coefficients at large x. The radial equations are invariant.
    auto v = Radial<R>{y.g, y.p * a, y.y * aa, y.w * aa * a, y.r / aa, y.q / a};
    v = v.template step<N>(h / a, false);
    y = {v.g, v.p / a, v.y / aa, v.w / (aa * a), v.r * aa, v.q * a};
    x += h;
    if (early && next <= 1e6 && x >= next * (1 - 1e-15)) {
      early->push_back(y.action());
      next *= 10;
    }
  }
  return y.action();
}
template <int N> void solve(DD g, DD p, DD d, double spacing, DD cut) {
  for (auto x : {min(cut, DD(1e8)), 4 * cut}) {
    for (int step = 0; step < 5; step++) {
      using R = Dual<1>;
      auto a = go<N>(R(g), R(p), R(d, 0, 1), x, spacing)[4];
      DD diff = a.x / a.dx[0];
      d -= diff;
      if (abs(diff) < 1.e-29)
        break;
    }
  }
  using L = Dual<3>;
  auto f = go<N>(L(g, 0, g / 2), L(p, 1, 1), L(d, 2, 1), cut, spacing);
  DD *n = f[4].dx;
  DD w = 2 * (1 - g), norm = n[0] * n[0] + n[1] * n[1] + n[2] * n[2],
     proj = (n[1] + w * n[2]) / norm;
  DD xi[3] = {proj * n[0], proj * n[1] - 1, proj * n[2] - w};
  DD sc = sqrt(double(xi[0] * xi[0] + xi[1] * xi[1] + xi[2] * xi[2]));
  for (auto &t : xi)
    t = t / sc;
  using Q = Dual<1, true>;
  Q varg(g, 0, g * xi[0] / 2);
  varg.q = g * xi[0] * xi[0] / 4;
  auto b = go<N>(varg, Q(p, 0, xi[1]), Q(d, 0, xi[2]), cut, spacing);
  cout << double(d) << ' ' << d.b;
  for (auto x : xi)
    cout << ' ' << double(x);
  for (int i = 0; i < 6; i++) {
    cout << ' ' << double(f[i].x);
    for (auto x : f[i].dx)
      cout << ' ' << double(x);
    cout << ' ' << double(b[i].dx[0]) << ' ' << double(b[i].q);
  }
  cout << endl;
}
int main(int argc, char **argv) {
  cout << setprecision(17);
  double g, p, d, t;
  if (argc > 1 && string(argv[1]) == "early") {
    while (cin >> g >> p >> d >> t) {
      DD a = g, b = p, c(d, t);
      using L = Dual<4, true>;
      double xi[3];
      cin >> xi[0] >> xi[1] >> xi[2];
      L ga(a, 1, a / 2), pp(b, 2, 1), dd(c, 3, 1);
      ga.dx[0] = a * xi[0] / 2;
      ga.q = a * xi[0] * xi[0] / 4;
      pp.dx[0] = xi[1];
      dd.dx[0] = xi[2];
      vector<array<L, 6>> early;
      go<38>(ga, pp, dd, DD(1e6), .14, &early);
      for (auto f : early) {
        for (auto u : f) {
          cout << double(u.x) << ' ';
          for (int j : {1, 2, 3, 0})
            cout << double(u.dx[j]) << ' ';
          cout << double(u.q) << ' ';
        }
        cout << endl;
      }
    }
    return 0;
  }
  while (cin >> g >> p >> d >> t) {
    try {
      if (argc > 1)
        solve<50>(g, p, d, .175, t);
      else
        solve<38>(g, p, d, .14, t);
    } catch (int) {
      cout << "failed" << endl;
    }
  }
}
