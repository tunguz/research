// Optional discovery only. Verify the generated tree in verify.py.
#include "simple.hpp"
using Vec = array<double, 15>;
constexpr double q = 7. / 24;
double fun(double x) {
  if (x < 1e-12)
    return 0;
  if (x >= 1)
    return .29289322;
  double c = sqrt(x);
  return (acos(1 - 2 * c) - sqrt(2.) * acos(sqrt((1 - c) / (1 + c)))) / M_PI;
}
int idx[5][5], R[15], C[15];
vector<pair<double, double>> tangent;
void init() {
  int z = 5;
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < i; j++) {
      idx[i][j] = idx[j][i] = z;
      R[z] = j;
      C[z++] = i;
    }
  for (double c : {.00007, .0004, .002, .01, .03, .07, .12, .2, .33, .46, .6}) {
    double t = 1 / (2 * M_PI * (1 + c) * sqrt(c * (1 - c)));
    tangent.push_back({t, fun(c * c) - t * c * c});
  }
}
struct Box {
  Vec a, b;
  Box() {
    a.fill(0);
    b.fill(1);
  }
  void lin(int i, int j, int ap, int bp, int sign, Row &row) const {
    int k = idx[i][j];
    double s = ap ? a[j] : b[j], v = bp ? a[k] : b[k];
    row[k] += sign * s;
    row[j] += sign * v;
    row[N + 1] += sign * v * s;
  }
  int trim() {
    for (int r = 0; r < 3; r++) {
      for (int i = 1; i < 5; i++)
        b[i] = min(b[i], b[i - 1]);
      for (int i = 3; i >= 0; i--)
        a[i] = max(a[i], a[i + 1]);
      for (int i = 0; i < 5; i++) {
        double h = 3, l = 3;
        for (int j = 0; j < 5; j++)
          if (j != i) {
            h -= a[j];
            l -= b[j];
          }
        b[i] = min(b[i], h);
        a[i] = max(a[i], l);
      }
      for (int i = 0; i < 15; i++)
        if (a[i] > b[i] + 1e-10)
          return 0;
    }
    return 1;
  }
  void model(Feas &m) {
    for (int i = 0; i < 15; i++) {
      auto &d = m.add(b[i]);
      d[i] = 1;
      if (a[i] > 0)
        m.add(-a[i])[i] = -1;
    }
    for (int t : {1, -1}) {
      auto &p = m.add(t * 3);
      for (int i = 0; i < 5; i++)
        p[i] = t;
    }
    for (int i = 1; i < 5; i++) {
      auto &p = m.add(0);
      p[i] = 1;
      p[i - 1] = -1;
    }
    for (int i = 0; i < 5; i++)
      for (int t : {1, -1})
        for (int h = 0; h < 2; h++) {
          auto &p = m.add(t);
          p[i] = t;
          for (int j = 0; j < 5; j++)
            if (j != i)
              lin(i, j, h, h ^ (t < 0), t, p);
        }
    for (int k = 5; k < 15; k++) {
      int i = R[k], j = C[k];
      for (int e : {i, j}) {
        int f = e ^ i ^ j;
        for (int t = 0; t < 2; t++) {
          double z = t ? a[e] : b[e], y = t ? a[k] : b[k];
          auto &p = m.add(1 + b[f] * z * y);
          p[e] = 1 - b[f] * (1 - y);
          p[f] = 1;
          p[k] = b[f] * z;
        }
      }
      double l = a[k], r = b[k], fl = fun(l), fr = fun(r);
      m.add(fr + 2e-8)[k + 10] = 1;
      if (l > .42 && r > l + 1e-12) {
        fl = q + .99 * (fl - (1. - sqrt(.5)));
        fr = q + .99 * (fr - (1. - sqrt(.5)));
        double slope = (fr - fl) / (r - l);
        auto &p = m.add(fl - slope * l + 2e-8);
        p[k + 10] = 1;
        p[k] = -slope;
      } else if (l <= .42) {
        for (auto [t, z] : tangent) {

          auto &p = m.add(max(z, fr - t * r) + 2e-8);
          p[k + 10] = 1;
          p[k] = -t;
        }
      }
    }
    for (int ls = 1; ls < 32; ls++) {
      int n = __builtin_popcount(ls);
      if (n < 3)
        continue;
      if (n == 3) {
        auto &u = m.add(-1. / (288 * 288));
        for (int k = 5; k < 15; k++)
          if ((ls >> R[k] & 1) && (ls >> C[k] & 1))
            u[k] = -1;
        continue;
      }
      auto &p = m.add(.875 - n * q);
      for (int k = 5; k < 15; k++)
        if ((ls >> R[k] & 1) && (ls >> C[k] & 1))
          p[k + 10] = -1;
    }
    assert(m.m < M);
  }
};
int64_t nodes = 0, LP = 0, cut0 = 0;
int maxd = 0;
Feas m;
int64_t limit = 1000000;
void print(Box p) {
  for (int k = 0; k < 15; k++)
    cerr << k << " " << p.a[k] << " " << p.b[k] << " at " << m.pt[k] << "\n";
}
int dfs(Box p, int d) {
  if (++nodes > limit)
    return -1;
  maxd = max(maxd, d);
  if (nodes % 100000 == 0)
    cerr << "n " << nodes << " d " << d << " max " << maxd << " LP " << LP
         << " ops " << ops0 << " top " << p.a[0] << " " << p.a[1] << " "
         << p.a[2] << "\n";
  if (!p.trim()) {
    cout << "X\n";
    return 1;
  }
  m.m = 0;
  p.model(m);
  LP++;
  if (!m.solve()) {
    Row sum = {};
    static Feas f0;
    f0.m = 0;
    p.model(f0);
    for (int i = 0; i < m.m; i++)
      for (int j = 0; j < N + 2; j++)
        sum[j] += f0.d[i][j] * m.dual[i];
    double h = sum[N + 1];
    for (int k = 0; k < N; k++)
      h -= min(0., sum[k]);
    if (h < -1e-10) {
      cout << "D";
      for (int i = 0; i < m.m; i++) {
        auto y = llround(m.dual[i] * 1e14);
        if (y > 0)
          cout << " " << i << " " << y;
      }
      cout << "\n";
      cut0++;
      return 1;
    }
    m.pt.fill(.4);
  }
  if (d >= 120) {
    cerr << "deep\n";
    print(p);
    return 0;
  }
  double best = -1;
  int arg = 0;
  for (int k = 0; k < 15; k++) {
    double a = p.a[k], b = p.b[k], x = clamp(m.pt[k], a, b);
    double err = 0;
    if (k < 5) {
      for (int j = 0; j < 5; j++)
        if (j != k) {
          int e = idx[k][j];
          err += min(x - a, b - x) * (p.b[e] - p.a[e]);
        }
      err = .11 * (err + .13 * (b - a));
    } else {
      err =
          max(0., m.pt[k + 10] - (a > .42 ? q + .99 * (fun(x) - (1. - sqrt(.5)))
                                          : fun(x))) +
          .005 * (b - a);
      if (b - a < .00001)
        err = min(.00001, err);
    }
    if (err > best && b - a > 1e-7) {
      best = err;
      arg = k;
    }
  }
  cout << "B " << arg << "\n";
  Box r = p;
  double split = (p.a[arg] + p.b[arg]) * .5;
  p.b[arg] = split;
  r.a[arg] = split;
  int l = dfs(p, d + 1);
  if (l <= 0)
    return l;
  return dfs(r, d + 1);
}
int main(int argc, char **argv) {
  init();
  Box p;
  if (argc > 1)
    limit = atoll(argv[1]);
  int ok = dfs(p, 0);
  cerr << "done " << ok << " n " << nodes << " maxd " << maxd << " LP " << LP
       << " ops " << ops0 << " Farkas " << cut0 << " time "
       << double(clock()) / CLOCKS_PER_SEC << "\n";
  return ok == 1 ? 0 : 1;
}
