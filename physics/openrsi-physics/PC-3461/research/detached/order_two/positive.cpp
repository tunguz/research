// Order two from the end with positive inward W.
// See positive.md. Use the earlier divided interval solver unchanged.
#define PC3461_SLOPE_STRIP
#define PC3461_FACE_SLOPE
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"
namespace one {
#include "../positive_orders/negative.hpp"
double estimate2(double g, double q) {
  double lo = 0, hi = 4;
  for (int i = 0; i < 30; i++) {
    double w = (lo + hi) / 2;
    int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
    (n <= 2 ? lo : hi) = w;
  }
  return lo;
}
struct Tilt2 {
  double g0, q0, s, t;
  void select(double g, double q) {
    g0 = g;
    q0 = q;
    double h = 1. / 4096;
    auto near = [](double x) {
      return max(-128., min(128., std::round(x * 2048.) / 2048.));
    };
    s = near((estimate2(g + h, q) - estimate2(g - h, q)) / (2 * h));
    t = near((estimate2(g, q + h) - estimate2(g, q - h)) / (2 * h));
  }
};

struct Gate : Series, Tilt2 {
  long gates = 0, steps = 0;
  bool debug = false;
  int test(Axis ax) {
    try {
      auto [g, q, w] = ax;
      I tilt = s * (I(g.x) - g0) + t * (I(q.x) - q0);

      w = w + s * (g - g0) + t * (q - q0);
      I P = (1 - q) * w, D = q * w;
      if (w.hi() <= 0 || w.lo() >= 48)
        return BOUND;
      I ang = 2 * g * q * (1 - q) * w * w;
      if (ang.lo() > high || ang.hi() < low || (8 * g * g * P).lo() > 1 ||
          (g / 2 + 3 * P / 16 + D / 48).lo() > 1)
        return BOUND;

      if ((D - 2 * (1 - g) * (P - g)).lo() >= 0)
        return BOUND;

      X x = Series::initialDir<22>(ax, -g / 16, -3 * q * (1 - q) / 16,
                                   (2 - 3 * q) * w / 16, tilt, s, t);
      int stage = 0;
      I c(amp.x, amp.yr), dc(amp.v[3], amp.d);
      for (int k = 0; k < 200; k++) {
        steps++;
        I s[5], d[5];
        for (int j = 0; j < 5; j++) {
          s[j] = I(x[j].x, x[j].yr);
          double yd = x[j].d;
          for (int k = 4; k < 9; k++)
            yd += abs(x[j].v[k]) * p.s[k];
          d[j] = I(x[j].v[3], wide(yd));
        }
        auto [G, A, r, u, v] = s;
        auto [dg, da, dr, du, dv] = d;
        if (debug)
          printf("%d G %.4g +-%.2g A %.4g +-%.2g r %.4g +-%.2g u %.4g +-%.2g v "
                 "%.4g +-%.2g dv %.4g +-%.2g\n",
                 k, G.x, G.r, A.x, A.r, r.x, r.r, u.x, u.r, v.x, v.r, dv.x,
                 dv.r);
        if (G.lo() >= 1 || G.hi() <= 0)
          return ESCAPE;
        I H = G * (2 * G * (1 - G) + r * A + c * u) - sq(A);
        if (H.hi() <= 0)
          return ESCAPE;
        // The first compatible quadrant gives a lower bound on the actual
        // quadrant, including a choice of either closed quadrant at a zero.
        constexpr int signU[] = {1, -1, -1, 1, 1, -1},
                      signV[] = {1, 1, -1, -1, 1, 1};
        while (stage < 6 && ((signU[stage] > 0 ? u.hi() < 0 : u.lo() > 0) ||
                             (signV[stage] > 0 ? v.hi() < 0 : v.lo() > 0)))
          ++stage;
        if (stage == 6)
          return NODE;
        I U = c * u, V = -c * v;
        if (stage == 5 && A.lo() > 0 && U.lo() > 0 && r.hi() < 0) {
          I b = -r, br = .5 * b * b + 2 - 6 * G;
          if (br.hi() <= 0)
            return END;
          if (b.lo() >= 2.25 && (V - 3 * U).lo() > 0)
            return END;
          if (b.lo() >= 2.25 && G.lo() > .60 && A.hi() < .24 && U.hi() < .18 &&
              fixedK::positive(
                  {dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                  {A, U - b * A * .5, br, G * V - b * U, 1.5 * b * V - 10 * U},
                  dlg, b))
            return ++gates, HIT;
        }
        if (r.hi() <= -3) {
          I val = -r * v - I(-4, 2) * u;
          if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0 || v.hi() <= 0)
            return END;
        }
        if (r.hi() <= -4) {
          I b = -r, H(-3.5, .5);
          I val = b * v - H * u;
          if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0 || v.hi() <= 0)
            return END;
          // Compare at fixed b rather than fixed elapsed time.
          if ((b * A).mag() < 2 && (b * b * c * u).mag() < 3) {
            I shift = dr / (2 - 6 * G + r * r * .5);
            dg = dg + shift * A;
            da = da + shift * (r * A * .5 + c * u);
            du = du + shift * (r * u - G * v);
            dv = dv + shift * (10 * u - 1.5 * r * v);
            double z =
                max(dg.mag(), max((b * da / 8).mag(),
                                  (b * b * (c * du + dc * u) / 20).mag()));
            I lhs = b * dv - H * du;
            if (debug)
              printf("tangent %.5g +-%g rhs %.5g\n", lhs.x, lhs.r,
                     12 * u.mag() * z);
            // The absolute version of the cap tangent test accepts either sign.
            if ((lhs - I(12) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h = .334 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};
bool details = false;
int span = 1, zspan = 1;
struct Stats : Gate {
  long todo = 0;
  // Envelopes in integer grid units for the outstanding boxes.
  int imin = 1024, imax = 0, jmin = 1024, jmax = 0, zmin = 49 * 8192,
      zmax = -8192;
  void save(int i, int j, int k) {
    ++todo;
    imin = min(imin, i);
    imax = max(imax, i + span);
    jmin = min(jmin, j);
    jmax = max(jmax, j + span);
    zmin = min(zmin, k);
    zmax = max(zmax, k + zspan);
    if (details)
      printf("BOX %d %d %d %d %d\n", i, j, k, int(s * 2048), int(t * 2048));
  }
  long count[6]{};
  int depth = 0;
  void cover(orderzero::Axis a, int n = 0) {
    int b = test(a);

    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
    double bg = a.g.r * 2048 / span, bq = a.q.r * 2048 / span,
           bw = a.w.r * 16384 / zspan;
    if (max({bg, bq, bw}) <= 1) {
      assert(bg == 1 && bq == 1 && bw == 1);
      double i = (a.g.x - a.g.r) * 1024, j = (a.q.x - a.q.r) * 1024,
             k = (a.w.x - a.w.r) * 8192;
      assert(i == int(i) && j == int(j) && k == int(k));
      --count[OPEN];
      save(int(i), int(j), int(k));
      return;
    }
    assert(n < 32);
    // With large tilts, allow the axes to subdivide first.
    if (bg > 1)
      bg *= 1 + abs(s);
    if (bq > 1)
      bq *= 1 + abs(t);
    I &x = bq >= bg && bq >= bw ? a.q : bw >= bg ? a.w : a.g;
    // Exact dyadic bisection, retaining both endpoints.
    double l = x.x - x.r, r = x.x + x.r;
    x.r /= 2;
    x.x -= x.r;
    assert(x.x - x.r == l && (x.x + 2 * x.r) + x.r == r);
    cover(a, n + 1);
    x.x += 2 * x.r;
    cover(a, n + 1);
  }
};

void run(int g0, int g1, int q0, int q1, int jobs) {
  assert(0 <= g0 && g0 < g1 && g1 <= 128 && 0 <= q0 && q0 < q1 && q1 <= 128);
  std::vector<Axis> work;
  for (int i = g0; i < g1; i++)
    for (int j = q0; j < q1; j++)
      for (int k = -1; k < 55; k++) {
        I w = k == -1   ? I(-.5, .5)
              : k == 54 ? I(32.5, 16.5)
              : k < 48  ? I((k + .5) / 32, 1. / 64)
              : k < 53  ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                        : I(10, 6);
        work.push_back(
            Axis{I((i + .5) / 128, 1. / 256), I((j + .5) / 128, 1. / 256), w});
      }
  std::vector<Stats> stats(work.size());
  for (size_t i = 0; i < work.size(); i += 56) {
    Tilt2 a;
    a.select(work[i].g.x, work[i].q.x);
    assert(abs(a.s) <= 128 && abs(a.t) <= 128);
    assert(2048 * a.s == int(2048 * a.s) && 2048 * a.t == int(2048 * a.t));
    for (int j = 0; j < 56; j++)
      static_cast<Tilt2 &>(stats[i + j]) = a;
  }
  std::atomic_size_t index{0};
  std::vector<std::thread> pool;
  for (int i = 0; i < jobs; i++)
    pool.emplace_back([&] {
      checkEnvironment();
      for (;;) {
        auto j = index++;
        if (j >= work.size())
          return;
        stats[j].cover(work[j]);
      }
    });
  for (auto &t : pool)
    t.join();
  Stats total;
  for (auto &z : stats) {
    for (int j = 0; j < 6; j++)
      total.count[j] += z.count[j];
    total.steps += z.steps;
    total.gates += z.gates;
    total.depth = max(z.depth, total.depth);
  }
  for (size_t i = 0; i < stats.size(); i += 56) {
    Stats m;
    for (int k = 0; k < 56; k++) {
      auto &z = stats[i + k];
      m.imin = min(m.imin, z.imin);
      m.imax = max(m.imax, z.imax);
      m.jmin = min(m.jmin, z.jmin);
      m.jmax = max(m.jmax, z.jmax);
      m.zmin = min(m.zmin, z.zmin);
      m.zmax = max(m.zmax, z.zmax);
      m.todo += z.todo;
    }
    if (m.todo) {
      auto &z = stats[i];
      printf("RIDGE %d %d %d %d %d %d %d %d %d %d %ld\n", int(128 * z.g0),
             int(128 * z.q0), int(2048 * z.s), int(2048 * z.t), m.imin, m.imax,
             m.jmin, m.jmax, m.zmin, m.zmax, m.todo);
      total.todo += m.todo;
    }
  }
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] + total.todo ==
         long(work.size()) + c[0]);
  printf("COVER %2d %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld "
         "%8ld %8ld\n",
         g0, g1, q0, q1, work.size(), c[0], c[1], c[2], c[3], c[4], c[5],
         total.depth, total.steps, total.gates, total.todo);
  fflush(stdout);
}

} // namespace one
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 8 || argc == 9);
  one::details = argc == 9;
  if (one::details && atoi(argv[8]) == 2) {
    one::span = 2;
    one::zspan = 8;
  }
  one::low = atof(argv[6]);
  one::high = atof(argv[7]);
  assert(0 <= one::low && one::low < one::high && one::high <= .04);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  one::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
