// Local projection checks for order-zero slope ratios. See local.md.
#define PC3461_FACE_LIBRARY
#include "../../../verify_tail_faces.cpp"
#include <map>
#include <memory>
#include <mutex>
namespace leg {
constexpr int n = DEG, m = 2 * n - 3, tx = m, tw = m + 1, d = m + 2;
template <class T> using Row = std::array<T, d>;
template <class T> using Mat = Row<Row<T>>;
using P = Row<I>;
using R = Row<double>;
using A = Mat<double>;
using B = Mat<I>;
I symmetric(double r) { return {0, r}; }
I constant(double v) { return {v, abs(v) * 0x1p-48}; }
I b = I(5) / 14, q = I(9) / 14;
double kap, sup, sigma, alpha;
P xeval[5], wlin;
B wquad;
double Emax[n], Etail[3];
struct Term {
  int i, j, k;
  double c;
};
std::vector<Term> lo, hi;
void load() {
  int size;
  assert(scanf("%d%lf%lf%lf%lf", &size, &kap, &sup, &sigma, &alpha) == 5 &&
         size == n);
  auto val = []() {
    double v;
    assert(scanf("%lf", &v) == 1 && std::isfinite(v));
    return v;
  };
  for (int i = 0; i < n; i++) {
    for (int k = 0; k < 5; k++)
      xeval[k][i] = constant(val());
    Emax[i] = val();
  }
  for (auto &x : Etail)
    x = val();
  for (int i = n; i < m; i++)
    wlin[i] = constant(val());
  for (int i = 0; i < n; i++)
    for (int k = n; k < m; k++)
      wquad[i][k] = constant(val());
  assert(scanf("%d", &size) == 1);
  while (size--) {
    int i, j, k;
    assert(scanf("%d%d%d", &i, &j, &k) == 3);
    double c = val();
    (max({i, j, k}) < m ? lo : hi).push_back({i, j, k, c});
  }
  for (int i = 0; i < m; i++)
    if (i != 1 && i != 3)
      hi.push_back({i, tx, tw,
                    up(kap * (i == 0   ? 1.24
                              : i == n ? .6
                              : i < n  ? 1.74
                                       : 2.05))});
}
// The approximate inverses are trial matrices. Acceptance checks use only
// their finite binary entries and the strict inclusion tests below.
A invmat(A a, int count) {
  A id{};
  for (int i = 0; i < d; i++)
    id[i][i] = 1;
  for (int i = 0; i < count; i++) {
    int p = i;
    for (int j = i + 1; j < count; j++)
      if (abs(a[j][i]) > abs(a[p][i]))
        p = j;
    if (!(abs(a[p][i]) > 1.e-8))
      throw Bad{};
    std::swap(a[p], a[i]);
    std::swap(id[p], id[i]);
    double g = 1 / a[i][i];
    for (int j = 0; j < count; j++) {
      a[i][j] *= g;
      id[i][j] *= g;
    }
    for (int j = 0; j < count; j++)
      if (i != j) {
        g = a[j][i];
        for (int k = 0; k < count; k++) {
          a[j][k] -= g * a[i][k];
          id[j][k] -= g * id[i][k];
        }
      }
  }
  return id;
}
bool scaled(int i) { return (i >= 2 && i < n && i != 3) || i == tx; }
R guess(double s, double z, A &pc) {
  R y{};
  y[1] = s;
  y[3] = z;
  y[n] = 1;
  for (int it = 0; it < 14; it++) {
    R val{};
    A jac{};
    for (auto [i, j, k, c] : lo) {
      val[i] += c * y[j] * y[k];
      jac[i][j] += c * y[k];
      jac[i][k] += c * y[j];
    }
    val[0] += y[0];
    jac[0][0] += 1;
    val[1] = s;
    val[3] = z;
    val[n] += 1;
    double err = 0;
    for (int i = 0; i < m; i++) {
      if (scaled(i)) {
        for (int k = 0; k < m; k++)
          jac[i][k] *= z;
        jac[i][3] += val[i];
        val[i] *= z;
      }
      val[i] -= y[i];
      err = max(err, abs(val[i]));
      for (int k = 0; k < m; k++)
        jac[i][k] = (i == k) - jac[i][k];
    }
    pc = invmat(jac, m);
    if (err < 1.e-12)
      return y;
    for (int i = 0; i < m; i++)
      for (int j = 0; j < m; j++)
        y[i] += pc[i][j] * val[j];
  }
  throw Bad{};
}
double euclid(const P &y, int a, int e) {
  double s = 0;
  for (int i = a; i < e; i++) {
    double v = y[i].mag();
    s += v * v;
  }
  return wide(std::sqrt(s) + 0x1p-400);
}
double esup(const P &y) {
  double v = 0;
  for (int i = 0; i < n; i++)
    v += Emax[i] * y[i].mag();
  return wide(v);
}
// Evaluate -D, T, -b(R3-D), F. A mixed term is bounded by the
// norm of a column or row of the infinite tensor (see local.py).
P bil(const P &x, const P &w, B *jac = nullptr) {
  P val{};
  for (auto [i, j, k, c] : lo) {
    I v = constant(c);
    val[i] = val[i] + v * x[j] * w[k];
    if (jac) {
      (*jac)[i][j] = (*jac)[i][j] + v * w[k];
      (*jac)[i][k] = (*jac)[i][k] + v * x[j];
    }
  }
  for (auto [i, j, k, c] : hi) {
    I v = symmetric(c);
    val[i] = val[i] + v * x[j] * w[k];
    if (jac) {
      (*jac)[i][j] = (*jac)[i][j] + v * w[k];
      (*jac)[i][k] = (*jac)[i][k] + v * x[j];
    }
  }
  // A high input and a high output. Use Bessel instead of summing individual
  // modes.
  double wc = euclid(w, n, m), nc = euclid(x, 1, n);
  double f = wide(alpha * x[0].mag() + sigma * nc), g = wide(kap * sigma);
  double t = wide(f + .358 * esup(x)), u = wide(g + .358 * sup);
  double z = x[tx].mag(), v = w[tw].mag();
  val[tw] = val[tw] + symmetric(wide(f * v + g * z * (wc + v)));
  val[tx] = val[tx] + symmetric(wide(t * v + u * z * (wc + v)));
  if (jac) {
    auto &a = *jac;
    for (int j = 0; j < n; j++) {
      double c = j ? sigma : alpha;
      a[tw][j] = a[tw][j] + symmetric(wide(c * v));
      a[tx][j] = a[tx][j] + symmetric(wide((c + .358 * Emax[j]) * v));
    }
    for (int k = n; k < m; k++) {
      a[tw][k] = a[tw][k] + symmetric(wide(g * z));
      a[tx][k] = a[tx][k] + symmetric(wide(u * z));
    }
    a[tw][tx] = symmetric(wide(g * (wc + v)));
    a[tx][tx] = symmetric(wide(u * (wc + v)));
    a[tw][tw] = symmetric(wide(f + g * z));
    a[tx][tw] = symmetric(wide(t + u * z));
  }
  return val;
}
double pre(double h) {
#ifdef QUADRANT
  return 1 / (1 - .643 * min(h, 0.));
#else
  (void)h;
  return 1;
#endif
}
// Residual = fixed point map minus the unknown. For high outputs
// the Jacobian returned here already includes the added identity.
P system(const P &y, I s, I z, B *jac = nullptr, double diag = 1) {
  P f = bil(y, y, jac);
  f[0] = f[0] + y[0];
  f[n] = f[n] + 1;
  f[1] = s;
  f[3] = z;
  if (jac)
    (*jac)[0][0] = (*jac)[0][0] + 1;
  for (int i = 0; i < d; i++) {
    if (scaled(i)) {
      if (jac) {
        for (auto &a : (*jac)[i])
          a = a * y[3];
        (*jac)[i][3] = (*jac)[i][3] + f[i];
      }
      f[i] = f[i] * y[3];
    }
    f[i] = f[i] - y[i];
    if (jac && i < m)
      (*jac)[i][i] = (*jac)[i][i] - 1;
  }
  if (diag != 1) {
    f[tw] = diag * f[tw];
    if (jac) {
      for (I &t : (*jac)[tw])
        t = diag * t;
      I c = (I(1) - diag) +
            diag *
                I(0.5 * (.642 + alpha), wide(0.5 * (alpha - .642) + 1.e-12)) *
                y[0];
      (*jac)[tw][tw] =
          symmetric(wide(c.mag() + diag * (sigma * euclid(y, 1, n) +
                                           kap * sigma * y[tx].mag())));
    }
  }
  return f;
}
P applyA(const A &a, const P &v) {
  P y = v;
  for (int i = 0; i < m; i++) {
    I s;
    for (int j = 0; j < m; j++)
      s = s + a[i][j] * v[j];
    y[i] = s;
  }
  return y;
}
B lin(const A &a, const P &y) {
  B J{};
  system(y, 0, 0, &J, pre(y[0].x));
  B L = J;
  for (int i = 0; i < m; i++)
    for (int j = 0; j < d; j++) {
      I sum(i == j);
      for (int k = 0; k < m; k++)
        sum = sum + a[i][k] * J[k][j];
      L[i][j] = sum;
    }
  return L;
}
P bigger(P y, const R &r) {
  for (int i = 0; i < d; i++)
    y[i] = y[i] + symmetric(r[i]);
  return y;
}
R radii(const B &D, const P &loss, double factor = 1.03) {
  A Q{};
  R x{};
  for (int i = 0; i < d; i++)
    for (int j = 0; j < d; j++)
      Q[i][j] = (i == j) - D[i][j].mag();
  A a = invmat(Q, d);
  for (int i = 0; i < d; i++) {
    for (int j = 0; j < d; j++)
      x[i] += a[i][j] * (loss[j].mag() + 1.e-14);
    if (!(x[i] > 0 && x[i] < 1.e4))
      throw Bad{};
    x[i] *= factor;
  }
  return x;
}
bool fits(const B &D, const P &loss, const R &r) {
  for (int i = 0; i < d; i++) {
    double sum = loss[i].mag();
    for (int j = 0; j < d; j++)
      sum += D[i][j].mag() * r[j];
    if (!(wide(sum) < r[i]))
      return false;
  }
  return true;
}
// A single certified contraction, followed by linear solves for
// derivatives on the same rectangle of input parameters.
struct Patch {
  P center{}, y{};
  A a;
  B D;
  R radius;
  void enclose(I s, I z) {
    R trial = guess(s.x, z.x, a);
    for (int i = 0; i < d; i++)
      center[i] = I(trial[i]);
    P loss = applyA(a, system(center, s, z, nullptr, pre(center[0].x)));
    D = lin(a, center);
    for (int iter = 0; iter < 8; iter++) {
      radius = radii(D, loss, iter < 2 ? 1.12 : 1.03);
      y = bigger(center, radius);
      D = lin(a, y);
      if (fits(D, loss, radius))
        return;
    }
    throw Bad{};
  }
  P solve(const P &f) {
    P g = applyA(a, f), c{};
    g[tw] = g[tw] * (pre(center[0].x));
    for (int i = 0; i < m; i++)
      c[i] = I(g[i].x);
    P loss = g;
    for (int i = 0; i < d; i++) {
      loss[i] = loss[i] - c[i];
      for (int j = 0; j < m; j++)
        loss[i] = loss[i] + D[i][j] * c[j];
    }
    auto r = radii(D, loss);
    if (!fits(D, loss, r))
      throw Bad{};
    return bigger(c, r);
  }
};
} // namespace leg
namespace leg {
I linear(const P &y, int i) {
  I v;
  for (int j = 0; j < n; j++)
    v = v + xeval[i][j] * y[j];
  return v + symmetric(wide(y[tx].mag() *
                            (i < 3 ? Etail[i] : (i == 3 ? .372 : .743) * kap)));
}
I vl(const P &y) {
  I v;
  for (int j = n; j < m; j++)
    v = v + wlin[j] * y[j];
  return v + symmetric(
                 wide(7 * y[tw].mag() / ((n - 3) * std::sqrt(double(n - 3)))));
}
I vb(const P &x, const P &w) {
  I v;
  for (int j = 0; j < n; j++)
    for (int k = n; k < m; k++)
      v = v + wquad[j][k] * x[j] * w[k];
  // sum p_i(0)^2/c_i < 4 and sum p_i(0)^2/c_i^2 < 1.
  double e =
      (3 * euclid(x, 1, n) + 2.2 * esup(x)) * w[tw].mag() +
      (3 * kap + 2.2 * sup) * x[tx].mag() * (euclid(w, n, m) + w[tw].mag());
  return v + symmetric(wide(e));
}
struct Jet {
  I a, d, e;
  Jet(I a, I d = I(), I e = I()) : a(a), d(d), e(e) {}
  Jet(double a) : a(a) {}
};
Jet operator+(Jet x, Jet y) { return {x.a + y.a, x.d + y.d, x.e + y.e}; }
Jet operator-(Jet x, Jet y) { return {x.a - y.a, x.d - y.d, x.e - y.e}; }
Jet operator*(Jet x, Jet y) {
  return {x.a * y.a, x.a * y.d + x.d * y.a,
          x.a * y.e + 2 * x.d * y.d + x.e * y.a};
}
Jet operator/(Jet x, Jet y) {
  auto a = x.a / y.a;
  auto d = (x.d - a * y.d) / y.a;
  return {a, d, (x.e - 2 * d * y.d - a * y.e) / y.a};
}
Jet kval(const P &y, const P &u, const P &v) {
  auto f = [&](int j) { return Jet(linear(y, j), linear(u, j), linear(v, j)); };
  Jet z{y[3], u[3], v[3]}, V{vl(y) + vb(y, y), vl(u) + vb(y, u) + vb(u, y),
                             vl(v) + vb(y, v) + 2 * vb(u, u) + vb(v, y)};
  Jet m0 = I(3) / 14, G = m0 * (1 + b * f(0)), g = m0 * b * f(1),
      h = m0 * b * f(2), Q = b * (1 + f(3)), H = b * f(4),
      W = (b * root(I(720))) * z * V / (1 + f(3));
  Jet U = g / G, P = H * g + Q * h - Q * U * g + 2 * G * (1 - G);
  Jet dP = (6 * G - 2) * g + 2 * H * h + Q * G * W - H * g * U - 2 * Q * U * h +
           Q * U * U * g + 2 * g * (1 - 2 * G);
  Jet K =
      G * (H * (2 * U * P * P + P * dP) -
           Q * (U * U * P * P + U * P * dP + dP * dP) + (4 - 6 * G) * P * P) -
      P * P * P;
  return K / (I(3267) / 117649);
}
struct Info {
  I value, deriv, curve, ratio, D;
};
// Compute K, K_z and K_zz at fixed slope, and D.
Info info(Patch &p) {
  const P &y = p.y;
  P f{};
  f[1] = 1;
  auto us = p.solve(f);
  f[1] = 0;
  f[3] = 1;
  auto uz = p.solve(f);
  I H = 1 - q * y[0], D = H + q * y[1] * us[0], v = -q * y[1] * uz[0] / D;
  P u{};
  for (int i = 0; i < d; i++)
    u[i] = uz[i] + v * us[i];
  auto B = bil(u, u), C = bil(y, u), E = bil(u, y);
  for (int i = 0; i < d; i++)
    f[i] = 2 * (scaled(i) ? y[3] * B[i] + u[3] * (C[i] + E[i]) : B[i]);
  auto a = p.solve(f);
  auto k = kval(y, u, a), ks = kval(y, us, P{});
  I w = -q * y[1] * a[0] / D;
  return {k.a, k.d, k.e + ks.d * w, q * y[1] / H, D};
}
} // namespace leg
namespace leg {
constexpr int base = 1 << 14;
constexpr double unit = 1. / base / 64;
struct Cell {
  int l, r, b, t;
  P y;
};
struct Edge {
  int start, end, index;
  bool side;
};
struct Work {
  int rejected = 0, monotone = 0, curved = 0, edge = 0, deep = 0;
  std::vector<Cell> cells;
};
int jobs = 4;
double floorK = .5;
std::vector<int> high, low;
std::atomic<int> next;
std::atomic<bool> failed;
std::mutex lk;
void visit(Work &out, int x, int z, int h, int depth, int mask) {
  I s((x + h) * unit, h * unit), w((z + h) * unit, h * unit);
  const char *reason = "contraction";
  I k, dp, dd;
  try {
    auto holder = std::make_unique<Patch>();
    auto &p = *holder;
    p.enclose(s, w);
#ifdef QUADRANT
    reason = "barrier";
    I gl = 1, gr = 1;
    for (int i = 0; i < n; i++) {
      auto e = b * p.y[i] * root(I(2 * i + 1));
      gl = gl + (i % 2 ? -e : e);
      gr = gr + e;
    }
    I error = b * symmetric(wide(sup * p.y[tx].mag()));
    if ((gl + error).hi() < 0 || (gr + error).hi() < 0)
      out.rejected++;
    else if (mask) {
      reason = "outer edge";
      throw Bad{};
    } else {
      reason = "curvature";
      auto t = info(p);
      dp = t.deriv;
      dd = t.curve;
      k = t.value;
      if (t.D.lo() <= 0 || (1 - q * p.y[0]).lo() <= 0)
        throw Bad{};
      if (t.deriv.lo() > 0 || t.deriv.hi() < 0)
        out.monotone++;
      else if (t.curve.hi() < 0 || t.curve.lo() > 0)
        out.curved++;
      else
        throw Bad{};
    }
#else
    reason = "level";
    k = kval(p.y, P{}, P{}).a;
    if (k.hi() < floorK)
      out.rejected++;
    else if (mask) {
      reason = "outer edge";
      throw Bad{};
    } else {
      reason = "curvature";
      auto t = info(p);
      dp = t.deriv;
      dd = t.curve;
      if (t.D.lo() <= 0 || (1 - q * p.y[0]).lo() <= 0)
        throw Bad{};
      bool stationary = !(t.deriv.lo() > 0 || t.deriv.hi() < 0);
      if (stationary && k.lo() <= .5 && k.hi() >= .5) {
        I beta = (root(I(3)) - t.ratio) / (root(I(3)) + t.ratio);
        if (!((5 * beta).hi() < 2)) {
          reason = "midpoint ratio";
          throw Bad{};
        }
      }
      if (k.lo() <= floorK) {
        I beta = (root(I(3)) - t.ratio) / (root(I(3)) + t.ratio);
        if ((z <= 0 && z + 2 * h >= 0) &&
            (!((1000 * beta).lo() > 351 && (1000 * beta).hi() < 354))) {
          reason = "affine";
          throw Bad{};
        }
        if (stationary &&
            (!((100 * beta).lo() > 24 && (100 * beta).hi() < 27))) {
          reason = "extreme";
          throw Bad{};
        }
      }
      if (!stationary)
        out.monotone++;
      else if (t.curve.hi() < 0)
        out.curved++;
      else
        throw Bad{};
    }
#endif
    out.deep = max(out.deep, depth);
    if (mask)
      out.edge++;
    out.cells.push_back({x, x + 2 * h, z, z + 2 * h, p.y});
    return;
  } catch (Bad &) {
  }
  if (h < 2) {
    if (!failed.exchange(true))
      printf(
          "FAIL %s %.8f %.8f K %.6g +/-%.4g d %.6g +/-%.4g dd %.6g +/-%.4g\n",
          reason, s.x, w.x, k.x, k.r, dp.x, dp.r, dd.x, dd.r);
    return;
  }
  for (int i = 0; i < 2; i++)
    for (int j = 0; j < 2; j++)
      if (!failed)
        visit(out, x + 2 * i * (h / 2), z + 2 * j * (h / 2), h / 2, depth + 1,
              mask & ((i ? 2 : 1) | (j ? 8 : 4)));
}
void thread(Work &out) {
  while (!failed) {
    int i = int(high.size()) - 1 - next++;
    if (i < 0)
      return;
    for (int j = high[i] - 1; j >= -low[i] && !failed; j--) {
      int mask = 4 * (j == -low[i]);
#ifndef QUADRANT
      mask += 8 * (j == high[i] - 1);
#endif
      if (i + 1 == int(high.size()) || j < -low[i + 1] || j >= high[i + 1])
        mask += 2;
      if (i > 0 && (j < -low[i - 1] || j >= high[i - 1]))
        mask += 1;
      visit(out, i * base, j * base, base / 2, 0, mask);
    }
  }
}
// Prove injectivity on a box including both roots at a shared edge.
bool inject(P y, const Cell &c) {
  A a;
  auto ctr = guess(.5 * (c.l + c.r) * unit, .5 * (c.b + c.t) * unit, a);
  auto D = lin(a, y);
  return fits(D, P{}, radii(D, P{}));
}
void glue(const std::vector<Cell> &cells,
          const std::vector<std::pair<int, int>> &pairs) {
  while (!failed) {
    int id = next++;
    if (id >= int(pairs.size()))
      return;
    auto [l, r] = pairs[id];
    bool flip = r < 0;
    auto &c = cells[l];
    auto &e = cells[flip ? ~r : r];
    P y;
    for (int j = 0; j < d; j++) {
      auto v = c.y[j], w = e.y[j];
      if (flip && j < m && ((j < n ? j : j - n) & 1))
        w = -w;
      y[j] = {v.x, max(v.r, wide((w - I(v.x)).mag()))};
    }
    try {
      if (inject(y, c))
        continue;
    } catch (Bad &) {
    }
    if (!failed.exchange(true))
      printf("FAIL glue %.8f %.8f %.8f %.8f %.8f %.8f\n", c.l * unit,
             c.b * unit, (c.r - c.l) * unit, e.l * unit, e.b * unit,
             (e.r - e.l) * unit);
  }
}
std::vector<std::pair<int, int>> adjacent(const std::vector<Cell> &cells) {
  std::map<int, std::vector<Edge>> edges;
  for (int i = 0; i < int(cells.size()); i++) {
    auto &c = cells[i];
    edges[c.l].push_back({c.b, c.t, i, true});
    edges[c.r].push_back({c.b, c.t, i, false});
    edges[c.b + 1000 * base].push_back({c.l, c.r, i, true});
    edges[c.t + 1000 * base].push_back({c.l, c.r, i, false});
#ifndef QUADRANT
    if (c.l == 0)
      edges[0].push_back({-c.t, -c.b, ~i, false});
#endif
  }
  std::vector<std::pair<int, int>> pairs;
  for (auto &[k, row] : edges) {
    std::sort(row.begin(), row.end(),
              [](auto a, auto b) { return a.start < b.start; });
    for (size_t i = 0; i < row.size(); i++) {
      auto a = row[i];
      for (size_t j = i + 1; j < row.size() && row[j].start < a.end; j++) {
        auto b = row[j];
        assert(a.side != b.side);
        pairs.emplace_back(a.side ? a.index : b.index,
                           a.side ? b.index : a.index);
      }
    }
  }
  return pairs;
}
} // namespace leg
int main(int argc, char **argv) {
  using namespace leg;
  assert(argc == 2 && std::fegetround() == FE_TONEAREST);
  jobs = atoi(argv[1]);
  assert(jobs >= 1 && jobs <= 12);
  load();
#ifdef QUADRANT
  high.resize(104, 0);
  low.resize(104, 52);
  floorK = 0;
#else
  int width, top, bot;
  assert(scanf("%lf", &floorK) == 1);
  while (scanf("%d%d%d", &width, &bot, &top) == 3) {
    assert(width > int(low.size()) && width <= 128 && bot > 0 && top > 0 &&
           bot <= 64 && top <= 64);
    high.resize(width, top);
    low.resize(width, bot);
  }
  assert(low.size() == 92 && high[0] == low[0] && floorK == .25);
#endif
  std::vector<Work> workers(jobs);
  std::vector<std::thread> threads;
  for (int i = 0; i < jobs; i++)
    threads.emplace_back(thread, std::ref(workers[i]));
  for (auto &t : threads)
    t.join();
  if (failed)
    return 1;
  Work all;
  for (auto &w : workers) {
    all.cells.insert(all.cells.end(), w.cells.begin(), w.cells.end());
    all.rejected += w.rejected;
    all.curved += w.curved;
    all.monotone += w.monotone;
    all.edge += w.edge;
    all.deep = max(all.deep, w.deep);
  }
  printf("PASS N=%d K/K0 >= %.10g, %zu leaves, %d excluded, %d monotone, %d "
         "curved, %d boundary, depth %d\n",
         n, floorK, all.cells.size(), all.rejected, all.monotone, all.curved,
         all.edge, all.deep);
  fflush(stdout);
  auto pairs = adjacent(all.cells);
  next = 0;
  threads.clear();
  for (int i = 0; i < jobs; i++)
    threads.emplace_back(glue, std::cref(all.cells), std::cref(pairs));
  for (auto &t : threads)
    t.join();
  if (failed)
    return 1;
  printf("PASS %zu shared edges\n", pairs.size());
#ifdef QUADRANT
  printf("PASS physical barriers and regularity or nonzero fixed-ratio "
         "curvature in same-sign quadrant\n");
#else
  printf("PASS at K0/4: .351 < exp(-ra) < .354 and .24 < exp(-r*) < .27\n");
  printf("PASS at K0/2: exp(-r*) < .4\n");
#endif
}
