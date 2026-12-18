// Limiting order-zero slope ratio on the A and B faces.
#define PC3461_FIXED_K
#define PC3461_FACE_SLOPE
#include "zero_divided.cpp"
namespace face {
using namespace orderzero;
struct Col {
  I N, g, a, d, ell, dir;
  double z() const { return max(g.mag(), max(a.mag(), d.mag())); }
  Col plus(I k, Col y) const {
    return {N + k * y.N, g + k * y.g,     a + k * y.a,
            d + k * y.d, ell + k * y.ell, dir + k * y.dir};
  }
};
I powerExp(I y) {
  // Evaluate at each endpoint separately.
  auto val = [](I a) {
    I x = a / 64, p(1);
    if (x.mag() > .25)
      throw Bad{};
    for (int i = 14; i >= 1; i--)
      p = 1 + x * p / i;
    p = p + I(0, 0x1p-65);
    for (int i = 0; i < 6; i++)
      p = p * p;
    return p;
  };
  I l = val(y.lo()), u = val(y.hi());
  return (l + u) / 2 + I(0, ((u - l) / 2).mag());
}
using Vec = std::array<I, 6>;
constexpr int C[6][6] = {
    {-1117, 358, -1567, 38, 1173, 0},  {358, -2000, -760, -1201, 1001, 0},
    {-1567, -760, 897, -1238, 100, 0}, {38, -1201, -1238, -2000, -2000, 0},
    {1173, 1001, 100, -2000, 1120, 0}, {0, 0, 0, 0, 0, 340}};
constexpr int E[6][6] = {
    {-2000, -829, -2000, -519, 1129, 0}, {-829, -2000, -548, -1858, 936, 0},
    {-2000, -548, 1617, -628, -265, 0},  {-519, -1858, -628, -2000, -2000, 0},
    {1129, 936, -265, -2000, 1499, 0},   {0, 0, 0, 0, 0, 1700}};
using Mat = const int (&)[6][6];
I bil(Mat c, const Vec &a, const Vec &b) {
  I u(0);
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      u = u + c[i][j] * a[i] * b[j];
  return u;
}
bool twoPlane(Mat m, Vec a, Vec b) {
  for (int k : {5, 2}) {
    double c = a[k].x, d = a[4].x, e = b[k].x, f = b[4].x;
    double z = c * f - d * e;
    if (!(abs(z) > 1e-18))
      continue;
    Vec x, y;
    for (int i = 0; i < 6; i++) {
      x[i] = (f / z) * a[i] - (d / z) * b[i];
      y[i] = (-e / z) * a[i] + (c / z) * b[i];
    }
    I xx = bil(m, x, x), yy = bil(m, y, y), xy = bil(m, x, y);
    if (xx.lo() > 0 && yy.lo() > 0 &&
        (I(xx.lo()) * I(yy.lo()) - sq(I(xy.mag()))).lo() > 0)
      return true;
  }
  return false;
}
struct Path : Series {
  X x;
  I s[5], d[5];
  void get() {
    for (int j = 0; j < 5; j++) {
      s[j] = I(x[j].x, x[j].yr);
      double yd = x[j].d;
      for (int k = 4; k < 9; k++)
        yd += abs(x[j].v[k]) * p.s[k];
      d[j] = I(x[j].v[3], wide(yd));
    }
  }
  Vec corrected() {
    auto [G, A, r, u, v] = s;
    auto [dg, da, dr, du, dv] = d;
    I B = -r, c(amp.x, amp.yr), dc(amp.v[3], amp.d);
    I U = c * u, V = -c * v, shift = 2 * dlg / B;
    Vec z{dg + shift * A, da + shift * (U - B * A * .5),
          -dr + shift * (B * B * .5 + 2 - 6 * G),
          dc * u + c * du + shift * (G * V - B * U),
          -dc * v - c * dv + shift * (1.5 * B * V - 10 * U)};
    // Sixth component is the variation of the distinguished x/sqrt(Q).
    I h = z[0], j = z[1], k = -z[2], m = z[3], n = z[4];
    I GP = 2 * G * G * (1 - G) + G * (r * A + U) - A * A;
    I S = 2 * G * (A + r * U) + G * G * V - A * U;
    I dGP = (4 * G - 6 * G * G + r * A + U) * h + G * (k * A + r * j + m) -
            2 * A * j;
    I dS = 2 * h * (A + r * U + G * V) + 2 * G * (j + k * U + r * m) +
           G * G * n - j * U - A * m;
    z[5] = k - 1.5 * (dS - (S / GP) * dGP) / GP;
    return z;
  }
  Col column(I dir) {
    auto [G, A, r, u, v] = s;
    auto [dg, da, dr, du, dv] = d;
    I b = -r;
    I c(amp.x, amp.yr), dc(amp.v[3], amp.d);
    I shift = dr / (2 - 6 * G + r * r * .5);
    dg = dg + shift * A;
    da = da + shift * (r * A * .5 + c * u);
    du = du + shift * (r * u - G * v);
    dv = dv + shift * (10 * u - 1.5 * r * v);
#ifdef PC3461_SLOPE_STRIP
    I H(-3.5,.5);
#else
    I H = b * v / u;
#endif
    return {b * dv - H * du,      dg,
            b * da / 8,           b * b * (c * du + dc * u) / 20,
            dlg + shift * r * .5, dir};
  }
};
bool tail = false;
bool decreasing(Col x, Col y, I u, I t, bool debug) {
  // Normalize a putative tangent as x+k*y and enclose k.
  I cost = I(12) * u.mag();
  I margin = (y.N.x < 0 ? -y.N : y.N) - cost * y.z();
  if (margin.lo() <= 0)
    return false;
  double k = -x.N.x / y.N.x;
  Col c = x.plus(k, y);
  double rad = ((c.N.mag() + cost * c.z()) / margin).mag();
  Col z = c.plus(I(0, rad), y);
  I error = I(15) * t * z.z();
  if (debug)
    printf(" N %.6g %.6g margin %.6g k %.6g +-%.6g dir %.6g +- %.6g log %.6g "
           "+-%.6g cost %.6g\n",
           x.N.x, y.N.x, margin.lo(), k, rad, z.dir.x, z.dir.r, z.ell.x,
           z.ell.r, error.mag());
  I slope = z.ell + I(0, error.mag());
  if (tail)
    return slope.lo() > 0 || slope.hi() < 0;
  return (z.dir * slope).hi() < 0;
}
double low = .98, high = 1.02;
int test(Axis ax, bool debug = false) {
  try {
    auto [g, q, w] = ax;
    I p = (1 - q) * w, D = q * w;
    if ((g / 2 + 3 * p / 16 + D / 48).lo() > 1)
      return BOUND;
    if (tail && (D - 2 * p).lo() > 0)
      return BOUND;
    Path a, b;
    a.x = a.initialDir<22>(ax, tail ? 0 : 1. / 16, tail ? 1. / 16 : 0,
                           tail ? -7. / 256 : 0);
    b.x = b.initialDir<22>(ax, 0, 0, 1. / 16);
    for (int i = 0; i < 250; i++) {
      a.get();
      b.get();
      auto [G, A, r, u, v] = a.s;
      I B = -r, c(a.amp.x, a.amp.yr);
      if (G.lo() >= 1 || G.hi() <= 0)
        return ESCAPE;
      if (v.hi() <= 0)
        return NODE;
      if (a.lg.lo() > 9 && high <= 64)
        return BOUND;
      if (tail) {
        if (G.lo() > .996 && r.lo() > 2.78 && r.hi() < 2.8284 && A.lo() > 0)
          return ESCAPE;
        I U = c * u, V = -c * v;
        if (U.lo() > 0 && A.lo() > 0 && B.lo() >= 2.25) {
          if ((B * B * .5 + 2 - 6 * G).hi() <= 0 || (V - 3 * U).lo() > 0)
            return END;
          if (B.lo() >= 2.25 && G.lo() > .60 && A.hi() < .24 && U.hi() < .18 &&
              twoPlane(C, a.corrected(), b.corrected()))
            return HIT;
          if (B.lo() >= 2.5 && G.lo() > .8 && A.hi() < .14 && U.hi() < .10 &&
              twoPlane(E, a.corrected(), b.corrected()))
            return HIT;
        }
      }
      if (B.lo() >= 3) {
        I val = B * v - I(-4, 2) * u;
        if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0)
          return END;
      }
      if (B.lo() >= 4) {
        I H(-3.5, .5), val = B * v - H * u;
        if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0)
          return END;
        I t = I(1) / sq(B);
        I beta = B * powerExp(a.lg + I(0, (8 * t).mag())) / 32;
        if (debug)
          printf("step %d g %.12g w %.12g B %.6g G %.6g beta %.6g +-%.6g u "
                 "%.6g a* %.6g d* %.6g\n",
                 i, g.x, w.x, B.x, G.x, beta.x, beta.r, u.x, (B * A).mag(),
                 (B * B * c * u).mag());
        if (beta.hi() < low || beta.lo() > high)
          return BOUND;
        if (B.lo() >= 8 && (B * A).mag() < 2 && (B * B * c * u).mag() < 3 &&
            u.hi() < 0) {
          auto x = a.column(-w), y = b.column(g);
          if (decreasing(x, y, u, t, debug) || decreasing(y, x, u, t, debug))
            return HIT;
        }
        if (B.lo() >= 16)
          return OPEN;
      }
      if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
        return OPEN;
      double h = (tail && ax.q.r < 1. / 16384 ? .212 : .32) /
                 (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
      if (!(h > 0 && h < 1))
        throw Bad{};
      a.x = a.step(a.x, h);
      b.x = b.step(b.x, h);
    }
  } catch (Bad &) {
  }
  return OPEN;
}
struct Result {
  long count[6]{};
  int depth = 0;
  void cover(Axis ax, int n = 0) {
    int j = test(ax);
    count[j]++;
    depth = max(depth, n);
    if (j)
      return;
    if (n >= 60) {
      printf("FAIL g%.14f w%.14f\n", tail ? ax.q.x : ax.g.x, ax.w.x);
      test(ax, true);
      fflush(stdout);
      std::exit(1);
    }
    auto &a = tail ? ax.q : ax.g;
    auto &v = a.r >= ax.w.r ? a : ax.w;
    double l = v.x - v.r, r = v.x + v.r;
    v.r *= .5;
    v.x -= v.r;
    assert(v.x - v.r == l && (v.x + 2 * v.r) + v.r == r);
    cover(ax, n + 1);
    v.x += 2 * v.r;
    cover(ax, n + 1);
  }
};
void run(int q, int start, int end, int jobs) {
  assert(0 <= q && q <= 2);
  tail = q == 2;
  assert(0 <= start && start < end && end <= (tail ? 86 : 64));
  std::vector<Axis> work;
  for (int i = start; i < end; i++) {
    if (tail) {
      I t((i + .5) / 128, 1. / 256);
      if (i >= 44 && i < 58) {
        // Predivide the difficult central interval across workers.
        for (int j = 0; j < 16; j++) {
          I y(t.x + (j - 7.5) / 2048, 1. / 4096);
          for (int k = 0; k < 16; k++)
            work.push_back({0, y, I(.75 + (k + .5) / 128, 1. / 256)});
        }
        work.push_back({0, t, I(.375, .375)});
        work.push_back({0, t, I(1.4375, .5625)});
        work.push_back({0, t, I(5, 3)});
        work.push_back({0, t, I(12, 4)});
        continue;
      }
      for (int j = 0; j < 32; j++)
        work.push_back({0, t, I((j + .5) / 16, 1. / 32)});
      for (int j = 2; j < 8; j++)
        work.push_back({0, t, I(j + .5, .5)});
      work.push_back({0, t, I(12, 4)});
      continue;
    }
    for (int j = 0; j < 32; j++)
      work.push_back(
          {I((i + .5) / 64, 1. / 128), q, I((j + .5) / 16, 1. / 32)});
    for (int j = 2; j < 8; j++)
      work.push_back({I((i + .5) / 64, 1. / 128), q, I(j + .5, .5)});
    if (q)
      work.push_back({I((i + .5) / 64, 1. / 128), q, I(28, 20)});
  }
  std::vector<Result> res(work.size());
  std::atomic_size_t index{0};
  std::vector<std::thread> pool;
  for (int i = 0; i < jobs; i++)
    pool.emplace_back([&] {
      checkEnvironment();
      for (;;) {
        auto j = index++;
        if (j >= work.size())
          return;
        res[j].cover(work[j]);
      }
    });
  for (auto &t : pool)
    t.join();
  Result total;
  for (auto &z : res) {
    for (int j = 0; j < 6; j++)
      total.count[j] += z.count[j];
    total.depth = max(total.depth, z.depth);
  }
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
  printf("PASS %d %d %d %zu %ld %ld %ld %ld %ld %ld %d\n", q, start, end,
         work.size(), c[0], c[1], c[2], c[3], c[4], c[5], total.depth);
  fflush(stdout);
}
} // namespace face
#ifndef PC3461_SLOPE_STRIP
int main(int argc, char **argv) {
  using namespace face;
  checkEnvironment();
  assert(argc == 7);
  low = atof(argv[4]);
  high = atof(argv[5]);
  assert(low >= 0 && high > low && high <= 64 && atoi(argv[6]) > 0);
  run(atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[6]));
}
#endif
