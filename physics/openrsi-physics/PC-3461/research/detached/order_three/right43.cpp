// Order-three, first node from the right. See right43.md.
#define PC3461_FACE_SLOPE
#define PC3461_FIXED_K
#include "../zero_divided.cpp"
namespace right43 {
using namespace orderzero;
constexpr double high = 1. / 1024;
#include "right43_node.hpp"

struct Gate : Series {
  long gates = 0, steps = 0;
  bool debug = false;
  int test(Axis ax) {
    try {
      auto [g, q, w] = ax;
      I P = (1 - q) * w, D = q * w;
      if (w.hi() <= 0 || w.lo() >= 48)
        return BOUND;
      I ang = 2 * g * q * (1 - q) * w * w;
      if (ang.lo() > high || (8 * g * g * P).lo() > 1 ||
          (g / 2 + 3 * P / 16 + D / 48).lo() > 1)
        return BOUND;

      if ((D - 2 * (1 - g) * (P - g)).hi() <= 0)
        return BOUND;

      X x = Series::initialDir<22>(ax, -g / 16, -3 * q * (1 - q) / 16,
                                   (2 - 3 * q) * w / 16);

      double length = 0;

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
        I U = c * u, V = -c * v;

        if (v.lo() <= 0 || length >= .8)
          return OPEN;
        length = 0;
        // Before the first node, the physical derivative G_x is concave.
        if (u.hi() <= 0 && A.hi() <= 0)
          return NODE;
        if (A.lo() >= 0 && u.lo() >= 0 && G.lo() > .76)
          return NODE;
        if (r.hi() <= -3)
          return NODE;
        if (G.lo() > .76 && u.hi() < 0)
          return NODE;
        if (A.lo() > 0 && G.lo() > .76)
          return NODE;
        if (u.hi() < 0 && v.lo() > 0 && (3 * u + v).hi() < 0) {
          I g1, a1, b1, u1, dB, dL;
          if (node(true, G, A, r, U, V, dg, da, dr, c * du + dc * u,
                   -c * dv - dc * v, dlg, g1, a1, b1, u1, dB, dL)) {
            if (debug)
              printf("node G %.7g+-%g A %.7g+-%g b %.7g+-%g U %.7g+-%g dB "
                     "%.7g+-%g dL %.7g+-%g\n",
                     g1.x, g1.r, a1.x, a1.r, b1.x, b1.r, u1.x, u1.r, dB.x, dB.r,
                     dL.x, dL.r);
            if (g1.hi() < .43 || g1.lo() > .76 || b1.hi() < .5 ||
                b1.lo() > 1.426 || a1.lo() > 0 || u1.lo() > -.009)
              return NODE;
            if (dB.hi() < 0 && dL.hi() < 0)
              return ++gates, HIT;
          }
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h = .334 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        if (u.hi() < 0)
          h = min(h, .047);
        length = h;
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};
struct Stats : Gate {
  long count[6]{};
  int depth = 0;
  void cover(orderzero::Axis a, int n = 0) {
    int b = test(a);

    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
    if (n >= 41) {
      printf("FAILED g%.16g q%.16g w%.16g\n", a.g.x, a.q.x, a.w.x);
      debug = true;
      test(a);
      std::exit(1);
    }

    double bg = 2 * a.g.r, bq = 2 * a.q.r, bw = a.w.r;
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
  constexpr int N = 128, stride = 56;
  for (int i = g0; i < g1; i++)
    for (int j = q0; j < q1; j++)
      for (int k = -1; k < stride - 1; k++) {

        I w = k == -1           ? I(-.5, .5)
              : k == stride - 2 ? I(32.5, 16.5)
              : k < 48          ? I((k + .5) / 32, 1. / 64)
              : k < 53          ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                                : I(10, 6);
        work.push_back(
            Axis{I((i + .5) / N, .5 / N), I((j + .5) / N, .5 / N), w});
      }
  std::vector<Stats> stats(work.size());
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
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
  printf("PASS %2d %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld "
         "%8ld\n",
         g0, g1, q0, q1, work.size(), c[0], c[1], c[2], c[3], c[4], c[5],
         total.depth, total.steps, total.gates);
  fflush(stdout);
}

} // namespace right43
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 6);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  right43::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
               jobs);
}
