// Verified parameter disks on the order-four matching surface.
#include <sstream>
#include <type_traits>
#define PC3461_FOUR
#define PC3461_VERTEX_CHART
#include "tilt_offset.cpp"
using namespace std;
template <class V> using Row = array<V, 7>;
template <class V> using State = array<V, 5>;
constexpr int N0 = 24;
// The negative sign uses D_L as unknown, the positive sign uses p_L.
// 0 = main    1 = first fold    2 = second fold    3 = positive path
int mode;
bool second() { return mode >= 2; }
bool fold() { return mode == 1 || mode == 2; }
int scaleG() { return fold() ? 6 : 1; }
int scaleK() { return fold() ? 4 : 1; }
struct Fail {
  const char *why;
};
void require(bool ok, const char *why) {
  if (!ok)
    throw Fail{why};
}
template <class V>
void tail(const Row<V> *w, int n, Row<V> &res, double length, bool axis) {
  require(length < 10, "length");
  double c[7][N0 + 1], sum[7]{};
  for (int j = 0; j < 7; j++)
    for (int i = 0; i <= n; i++) {
      c[j][i] = tnorm(w[i][j]);
      sum[j] += c[j][i];
    }
  double e[7]{}, b = length / (n + 1), s[7], cross[7]{}, gu = 0;
  // Use direct positive sums for the high-degree bounds.
  for (int j = 0; j < 7; j++) {
    cross[j] = 0;
    double t = 0;
    for (int i = 0; i <= n; i++) {
      t += c[j][n - i];
      cross[j] += c[2][i] * t;
    }
  }
  double l = 0;
  for (int i = 0; i <= n; i++) {
    l += c[4][n - i];
    gu += c[0][i] * l;
  }
  bool ok = false;
  for (int pass = 0; pass < 22; pass++) {
    auto pp = [&](int j) {
      return cross[j] + e[2] * sum[j] + (sum[2] + e[2]) * e[j];
    };
    auto ln = [&](int j) { return c[j][n] + e[j]; };
    double z = gu + sum[4] * e[0] + (sum[0] + e[0]) * e[4];
    if (axis) {
      s[0] = b * ln(1) + 2 * length * pp(0);
      s[1] = b * ln(3) + 2 * length * pp(1);
      s[2] = 6 * s[0];
      s[3] = 2 * length * pp(3) + b * z;
      s[4] = 2 * length * pp(4) + 10 * s[3] / (n + 4);
      s[5] = 2 * length * pp(5);
      s[6] = 2 * length * pp(6) + b * ln(5);
    } else {
      s[0] = b * ln(1);
      s[1] = b * (.5 * pp(1) + ln(3));
      s[2] = b * (6 * ln(0) + .5 * pp(2));
      s[3] = b * (pp(3) + z);
      s[4] = b * (10 * ln(3) + 1.5 * pp(4));
      s[5] = b * .5 * pp(5);
      s[6] = b * ln(5);
    }
    ok = true;
    for (int j = 0; j < 7; j++)
      if (!(s[j] < .999 * e[j]))
        ok = false;
    if (ok)
      break;
    for (int j = 0; j < 7; j++)
      e[j] = tup(1.45 * s[j]);
  }
  require(ok, "tail");
  if (axis)
    require(tup(2 * length * (sum[2] + e[2])) < .9, "axis");
  if constexpr (is_same_v<V, Jet>) {
    auto range = [&](int j) {
      I x = w[0][j].v;
      double u = e[j];
      for (int i = 1; i <= n; i++)
        u += tnorm(w[i][j].v);
      tinflate(x, tup(u));
      return x;
    };
    auto positive = [](I a) { return a.a[0] > tup(a.e); };
    require(positive(1 - range(0)), "warp upper");
    if (axis) {
      bool left = w[0][0].v.a[0] > .05;
      require(positive(range(5)), "R");
      require(positive((left != second() ? -1 : 1) * range(4)), "W axis");
      require(positive(range(left ? 0 : 1)), "axis positivity");
    } else
      require(positive(range(0)), "warp lower");
  }
  for (int j = 0; j < 7; j++)
    tinflate(res[j], e[j]);
}
template <class V> Row<V> cap(V g, V p, V D0, int r) {
  Row<V> w[N0 + 1];
  V d = D0 - 2 * (1 - g) * (p - g);
  w[0] = {g, p - 2 * g * (1 - g), 6 * g - 2, d, -10 * d / 3, 1, 0};
  auto y = w[0];
  if constexpr (is_same_v<V, Jet>) {
    if (testing) {
      require((g.v.a[0] > .05) == (r == 16), "side");
      if (r == 10 || !second())
        require(D0.v.a[0] > tup(D0.v.e), "D0");
      if (r == 10 || second())
        require(p.v.a[0] > tup(p.v.e), "pR");
    }
  }
  const V h = V(1) / (r * r);
  for (int n = 0; n < N0; n++) {
    auto &a = w[n];
    Row<V> z = {a[1], a[3], 0, 0, 0, 0, a[5]};
    for (int j = 0; j <= n; j++) {
      auto &b = w[j];
      auto &v = w[n - j];
      auto c = v[2];
      z[0] = z[0] + (2 * j) * (c * b[0]);
      z[1] = z[1] + (2 * j + 1) * (c * b[1]);
      z[3] = z[3] + (2 * j + 2) * (c * b[3]) + v[0] * b[4];
      z[4] = z[4] + (2 * j + 3) * (c * b[4]);
      z[5] = z[5] + (2 * j + 1) * (c * b[5]);
      z[6] = z[6] + (2 * j) * (c * b[6]);
    }
    for (int j : {0, 1, 3, 5, 6})
      z[j] = z[j] * h / (n + 1);
    z[2] = 6 * z[0];
    z[4] = (z[4] * h - 10 * z[3]) / (n + 4);
    w[n + 1] = z;
    for (int i = 0; i < 7; i++)
      y[i] = y[i] + z[i];
  }
  if (testing)
    tail(w, N0, y, tnorm(h), true);
  return {y[0],     y[1] / r, V(r), y[3] / (r * r), -y[4] / (r * r * r),
          y[5] / r, y[6]};
}
template <class V> Row<V> step5(State<V> init, V h) {
  Row<V> w[N0 + 1];
  auto &a = w[0];
  for (int j = 0; j < 5; j++)
    a[j] = init[j];
  a[5] = 1;
  a[6] = 0;
  auto y = a;
  for (int n = 0; n < N0; n++) {
    V ra = 0, rr = 0, ru = 0, gv = 0, rv = 0, rq = 0;
    for (int j = 0; j <= n; j++) {
      auto &b = w[j];
      auto &v = w[n - j];
      ra = ra + b[2] * v[1];
      rr = rr + b[2] * v[2];
      ru = ru + b[2] * v[3];
      gv = gv + b[0] * v[4];
      rv = rv + b[2] * v[4];
      rq = rq + b[2] * v[5];
    }
    V d = h / (n + 1);
    auto &b = w[n];
    w[n + 1] = {d * b[1],
                d * (.5 * ra + b[3]),
                d * (6 * b[0] - (n == 0 ? 2 : 0) - .5 * rr),
                d * (ru - gv),
                d * (10 * b[3] - 1.5 * rv),
                d * .5 * rq,
                d * b[5]};
    for (int j = 0; j < 7; j++)
      y[j] = y[j] + w[n + 1][j];
  }
  if (testing)
    tail(w, N0, y, tnorm(h), false);
  return y;
}
using Vecd = vector<double>;
using Matrix = vector<Vecd>;
using MatrixI = vector<vector<I>>;
using Pvec = vector<D>;
double center(I x) { return x.a[0]; }
int signum(I x) {
  return center(x) > tup(x.e) ? 1 : center(x) < -tup(x.e) ? -1 : 0;
}
struct Step {
  // Type 1 is a regular cap, 0 a fixed time, 2 the variable final time.
  int type, side, in, out;
  double h;
  Row<D> result{};
  Row<Jet> diff{};
  vector<int> cols{};
};
struct System {
  vector<Step> mesh;
  int dim = 5;
  Pvec x, res;
  D g, k;
  Vecd tube;
  MatrixI J;
  Matrix M;
  void setup(double left = 6.719646512968406,
             double right = 6.719646512968406) {
    for (int side : {0, 1}) {
      int in = side ? 1 : 0;
      mesh.push_back({1, side, in, dim, 0});
      in = dim;
      dim += 5;
      double remain = (side ? right : left) - (side ? 0 : .14);
      for (double s = 0; remain > 1e-12;) {
        double dh = min(.36 / (1 + 1.9 / (s + (side ? .20 : .125))), remain);
        bool last = remain - dh < 1e-12;
        if (!side && last) {
          dh += .14;
        }
        mesh.push_back(
            {(!side && last) ? 2 : 0, side, in, last ? -1 : dim, dh});
        if (last)
          break;
        in = dim;
        dim += 5;
        remain -= dh;
        s += dh;
      }
    }
    x.resize(dim);
    res.resize(dim);
    tube.resize(dim, 1e-6);
    for (auto &a : mesh) {
      if (a.type == 1)
        a.cols = a.side ? vector<int>{1, 2, 3} : vector<int>{0};
      else {
        for (int i = 0; i < 5; i++)
          a.cols.push_back(a.in + i);
        if (a.type == 2)
          a.cols.push_back(4);
      }
    }
    J = MatrixI(dim, vector<I>(dim));
    M = Matrix(dim, Vecd(dim));
  }
  template <class V> Row<V> eval(Step &b, V G, V K, array<V, 6> z) {
    if (b.type == 1) {
      if (b.side)
        return cap(z[0], z[1], z[2], 10);
      if (second())
        return cap(G, z[0], K / (2 * G * z[0]), 16);
      return cap(G, K / (2 * G * z[0]), z[0], 16);
    }
    State<V> y;
    for (int i = 0; i < 5; i++)
      y[i] = z[i];
    return step5(y, b.type == 2 ? V(b.h) + z[5] : V(b.h));
  }
  void init(array<double, 5> guess) {
    for (int i = 0; i < 5; i++)
      x[i] = guess[i];
    for (auto &b : mesh) {
      array<D, 6> z;
      for (int j = 0; j < int(b.cols.size()); j++)
        z[j] = x[b.cols[j]];
      auto u = eval(b, D(second() ? .1894305371243112 : .21153039827908887),
                    D(second() ? .0060987321539608 : .00025278035635990613), z);
      if (b.out >= 0)
        for (int i = 0; i < 5; i++)
          x[b.out + i] = u[i];
    }
  }
  void build(bool jac) {
    for (auto &v : res)
      v = 0;
    for (auto &b : mesh) {
      array<D, 6> z;
      array<Jet, 6> w;
      for (int j = 0; j < int(b.cols.size()); j++) {
        int c = b.cols[j];
        z[j] = x[c];
        if (jac) {
          w[j] = hull(z[j], tube[c]);
          w[j].d[j] = 1;
        }
      }
      b.result = eval(b, g, k, z);
      if (jac)
        b.diff = eval(b, Jet(hull(g)), Jet(hull(k)), w);
      for (int i = 0; i < 5; i++) {
        int r = b.out < 0 ? i : b.out + i;
        int sg = b.out < 0 && b.side && (i == 0 || i == 3) ? -1 : 1;
        if (b.out >= 0) {
          res[r] = -x[r];
          J[r][r] = -1;
        }
        res[r] = res[r] + sg * b.result[i];
        if (jac)
          for (int j = 0; j < int(b.cols.size()); j++)
            J[r][b.cols[j]] = sg * b.diff[i].d[j];
      }
    }
  }
  // Numerical inverse by eliminating the interior nodes.
  void inverse() {
    Matrix tmp(dim, Vecd(dim + 5));
    for (int j = 0; j < 5; j++)
      tmp[j][dim + j] = 1;
    for (auto &b : mesh)
      for (int i = 0; i < 5; i++) {
        int r = b.out < 0 ? i : b.out + i;
        // Need separate rows for the 5 constraints, first 5 columns store free
        // values.
        if (b.out >= 0) {
          auto &v = tmp[r];
          v[r] = -1;
          for (int c : b.cols)
            for (int j = 0; j < dim + 5; j++)
              v[j] += center(J[r][c]) * tmp[c][j];
        }
      }
    Matrix aug(5, Vecd(5 + dim));
    for (int i = 0; i < 5; i++) {
      for (auto &b : mesh)
        if (b.out < 0)
          for (int c : b.cols) {
            double a = center(J[i][c]);
            for (int j = 0; j < 5; j++)
              aug[i][j] += a * tmp[c][dim + j];
            for (int j = 0; j < dim; j++)
              aug[i][j + 5] -= a * tmp[c][j];
          }
      aug[i][5 + i] += 1;
    }
    for (int i = 0; i < 5; i++) {
      int a = i;
      for (int j = i + 1; j < 5; j++)
        if (abs(aug[j][i]) > abs(aug[a][i]))
          a = j;
      swap(aug[i], aug[a]);
      double q = aug[i][i];
      require(abs(q) > 1e-12, "pivot");
      for (auto &v : aug[i])
        v /= q;
      for (int k = 0; k < 5; k++)
        if (k != i) {
          double s = aug[k][i];
          for (int j = 0; j < dim + 5; j++)
            aug[k][j] -= s * aug[i][j];
        }
    }
    for (int i = 0; i < dim; i++)
      for (int j = 0; j < dim; j++) {
        double v = tmp[i][j];
        for (int k = 0; k < 5; k++)
          v += tmp[i][dim + k] * aug[k][5 + j];
        M[i][j] = v;
      }
  }
  void polish(int count) {
    for (int pass = 0; pass < count; pass++) {
      build(pass < 4);
      if (pass < 4)
        inverse();
      for (int i = 0; i < dim; i++) {
        D c;
        for (int j = 0; j < dim; j++)
          for (int u = 0; u < D::b + 1; u++)
            for (int v = 0; v <= D::b - u; v++)
              c.a[D::at(u, v)] += M[i][j] * res[j].a[D::at(u, v)];
        x[i] = x[i] - c;
      }
    }
  }
  // The Newton proposal, even the inverse M, can be arbitrary.
  // Rebuild F and F' with enclosures and require d+C*r < r throughout
  // the bidisk. F' is bounded on the entire tube used for uniqueness.
  Vecd check() {
    for (auto &v : x)
      v.e = 0;
    build(true);
    Matrix C(dim, Vecd(dim));
    Vecd d(dim);
    vector<vector<int>> use(dim);
    for (int j = 0; j < dim; j++)
      for (int i = 0; i < dim; i++)
        if (J[i][j].e != 0 || center(J[i][j]) != 0)
          use[j].push_back(i);
    for (int i = 0; i < dim; i++)
      for (int j = 0; j < dim; j++) {
        I r(i == j);
        for (int a : use[j])
          r = r - I(M[i][a]) * J[a][j];
        C[i][j] = tnorm(r);
        d[i] += abs(M[i][j]) * tnorm(res[j]);
      }
    Vecd r(dim), v(dim);
    for (int j = 0; j < 60; j++) {
      bool ok = true;
      for (int i = 0; i < dim; i++) {
        double s = tup(d[i]);
        for (int a = 0; a < dim; a++)
          s += C[i][a] * r[a];
        s = tup(s);
        if (!(r[i] > s))
          ok = false;
        v[i] = max(r[i], 1.15 * s);
      }
      if (ok) {
        require(*max_element(r.begin(), r.end()) < 5e-8, "tube");
        return r;
      }
      r = v;
      if (*max_element(r.begin(), r.end()) > .01)
        break;
    }
    throw Fail{"contraction"};
  }
  // Compose the scale and volume increments on the exact implicit
  // solution. Jet derivatives propagate the estimated node errors r.
  void result(const Vecd &r, ostream &out) {
    int nodes = 0, previous = 0;
    bool count = true;
    D q[2], len[2];
    for (auto &b : mesh) {
      auto exact = [&](int j) {
        D u = b.result[j];
        for (int a = 0; a < int(b.cols.size()); a++)
          tinflate(u, tup(tnorm(b.diff[j].d[a]) * r[b.cols[a]]));
        return u;
      };
      int h = b.side;
      int s = signum(hull(exact(4)));
      if (!s)
        count = false;
      if (b.type == 1)
        previous = (bool(h) != second()) ? -1 : 1;
      else {
        I step = b.h;
        if (b.type == 2)
          step = step + hull(x[4], r[4]);
        if (signum(step) != 1 || signum(.75 - step) != 1)
          count = false;
        require(signum(1 + step) == 1, "time");
      }
      if (s != previous)
        nodes++;
      previous = s;
      if (b.type == 1) {
        q[h] = exact(5);
        len[h] = exact(6);
      } else {
        len[h] = len[h] + q[h] * exact(6);
        q[h] = q[h] * exact(5);
      }
    }
    D Q = q[0] + q[1], L = len[0] * q[1] + len[1] * q[0];
    // log positive linear factors
    I Vg, Vk, Vgg, Vkk, Vggg, Vgk, bot, top;
    // Real sub-box, or the center of one horizontal edge. Add the
    // Cauchy bound on the derivative of the analytic remainder.
    auto partial = [](D a, int i, int j, int edge = 0) {
      I val, dx, dy;
      if (edge)
        dy = edge * .125;
      else {
        dx.e = fold() ? .084 : .5;
        dy.e = fold() ? .125 : .5;
      }
      for (int s = D::b - j; s >= i; s--) {
        I row;
        for (int t = D::b - s; t >= j; t--) {
          int z = 1;
          for (int k = 0; k < i; k++)
            z *= s - k;
          for (int k = 0; k < j; k++)
            z *= t - k;
          row = row * dy + I(a.a[D::at(s, t)]) * z;
        }
        val = val * dx + row;
      }
      double f = (i == 3 ? 6 : ((i == 2 || j == 2) ? 2 : 1));
      for (int h = 0; h < i; h++)
        f *= fold() ? 1.1 : 2;
      for (int h = 0; h < j; h++)
        f *= fold() ? 1.15 : 2;
      tinflate(val, tup(f * a.e));
      return val;
    };
    auto logs = [&](D a, I scale) {
      I y = partial(a, 0, 0);
      require(center(y) > tup(y.e), "argument");
      I dg = partial(a, 1, 0) / y, dk = partial(a, 0, 1) / y;
      Vg = Vg + scale * dg;
      Vk = Vk + scale * dk;
      Vgg = Vgg + scale * (partial(a, 2, 0) / y - dg * dg);

      if (fold()) {
        Vgk = Vgk + scale * (partial(a, 1, 1) / y - dg * dk);
        Vggg =
            Vggg + scale * (partial(a, 3, 0) / y -
                            3 * dg * partial(a, 2, 0) / y + 2 * dg * dg * dg);
        bot = bot + scale * partial(a, 1, 0, -1) / partial(a, 0, 0, -1);
        top = top + scale * partial(a, 1, 0, 1) / partial(a, 0, 0, 1);
      }
      Vkk = Vkk + scale * (partial(a, 0, 2) / y - dk * dk);
    };
    L = L / Q;
    q[0] = q[0] / Q;
    q[1] = q[1] / Q;
    Q = 1;
    auto zero = mode == 3 && 2 * k.a[0] == k.a[D::at(0, 1)];
    D small = L - 2 * Q + 3 * q[1];
    if (!zero)
      logs(small, -tsqrt(I(2)));
    for (auto a : {2 * L - Q, L - 2 * Q + 3 * q[0], L + Q, 2 * L - Q + 3 * q[0],
                   2 * L - Q + 3 * q[1]})
      logs(a, -tsqrt(I(2)));
    logs(L, 6 * tsqrt(I(2)));
    logs(q[0], -1);
    logs(q[1], -1);
    double w = g.a[D::at(1, 0)], u = 4096 * k.a[D::at(0, 1)];
    I K = 4096 * partial(k, 0, 0);
    // Return signs of J_g, k J_k, J_gg, k^2 J_kk, where k=4096 K.
    // For folds only the signs of J_ggg and J_gk are used.
    Vg = Vg / w;
    Vk = 1 + K * Vk / u;
    Vgg = Vgg / w / w;
    Vkk = -1 + K * K * Vkk / u / u;
    if (zero) {
      // The A-C length identity gives small(g,0)=0.
      I d = partial(small, 0, 1);
      require(signum(d) == 1, "zero derivative");
      // Mean value theorem: the denominator encloses a DIFFERENT
      // derivative at some intermediate angular constant.
      Vk = Vk - tsqrt(I(2)) * d / d;
      Vg = Vgg = Vkk = I();
    }
    if (count)
      require(nodes == 4, "order");
    out << signum(Vg) << " " << signum(Vk) << " " << signum(Vgg) << " "
        << signum(Vkk) << " " << count;
    if (fold()) {
      auto edge = [&](I v) {
        v = v / w;
        tinflate(v, tup(tnorm(Vgg) * w / (2 * scaleG())));
        return signum(v);
      };
      out << " " << signum(Vggg) << " " << signum(Vgk) << " " << edge(bot)
          << " " << edge(top) << " "
          << signum(Vk + (second() ? I(11) / 10 : I(2) / 5));
    }
    auto vertex = [&](I a, I b) {
      for (int j = 0; j < dim; j++) {
        I value;
        for (int i = D::b; i >= 0; i--) {
          I row;
          for (int t = D::b - i; t >= 0; t--)
            row = row * b + x[j].a[D::at(i, t)];
          value = value * a + row;
        }
        tinflate(value, r[j]);
        double n = round(center(value) * 0x1p24);
        require(abs(n) < 1e9 && tnorm(value * 0x1p24 - n) < 2, "corner");
        out << " " << int(n);
      }
    };
    for (double a : {-.5, .5})
      for (double b : {-.5, .5})
        vertex(I(a) / scaleG(), I(b) / scaleK());
    // Extra comparison of the known Arb saddle with the uniqueness tube.
    I ga = 3721282120575.0 * 0x1p-44, ka = 18214744299345.0 * 0x1p-44;
    ga.e = ka.e = 0x1p-44;
    I xi = (ga - g.a[0]) / w, eta = (ka - 4096 * k.a[0]) / u;
    if (!mode && tnorm(xi) < .5 && tnorm(eta) < .5) {
      out << " link";
      vertex(xi, eta);
      for (auto &b : mesh)
        if (!b.side && b.type != 1)
          out << " " << hexfloat << b.h;
      out << " right";
      for (auto &b : mesh)
        if (b.side && b.type != 1)
          out << " " << hexfloat << b.h;
    }
  }
};
int main() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double small = numeric_limits<double>::min();
  assert(small * .5 > 0 && (small * .5) * 2 == small);
  double g, rg, k, rk;
  while (cin >> mode >> g >> rg >> k >> rk) {
    try {
      testing = false;
      System s;
      s.setup();
      require(s.dim == 405 && rg > 0 && rk > 0, "input");
      s.g = g;
      s.k = k / 4096;
      s.g.a[D::at(1, 0)] = rg * scaleG();
      s.k.a[D::at(0, 1)] = rk * scaleK() / 4096;
      if (second())
        s.init({1.3280324328232744, .0256445154241526, .2509648118881054,
                .47380783145129984, .324933976133682});
      else
        s.init({.8572193782189022, .000962389372114343, .2785979073732345,
                .4713946592077655, 0});
      s.polish(mode == 3 ? 17 : 11);
      testing = true;
      auto r = s.check();
      ostringstream out;
      s.result(r, out);
      cout << out.str() << endl;
    } catch (Fail &f) {
      cout << "fail " << f.why << endl;
    } catch (exception &e) {
      cout << "fail " << e.what() << endl;
    }
  }
}
