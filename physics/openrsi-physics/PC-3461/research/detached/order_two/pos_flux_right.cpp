// Test the order-two right section. All variations have fixed K and fixed
// initial G²P.
#define PC3461_FACE_SLOPE

#define PC3461_FIXED_K
#include "../zero_divided.cpp"
namespace positive_right {
using namespace orderzero;
constexpr double high = 1. / 256;
#include "pos_flux_node.hpp"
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

      double before = 32, length = 0;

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
        // The opposing, positive W end was selected by the central flux.
        if (G.lo() >= .875 && r.hi() < 0 && r.lo() >= -3 && A.hi() <= 0)
          return ESCAPE;
        if (G.lo() >= .7421875 && r.hi() < 0 &&
            (12 * G - 4 - sq(r)).lo() >= 0 && A.hi() <= 0)
          return ESCAPE;
        if ((2 * sq(G * H) - ang).lo() > 0) {
          I S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((r * H - S).hi() < 0 && (G * S + A * H).hi() < 0)
            return NODE;
        }
        // Check v strictly positive since the initial cut.
        if (v.lo() <= 0 ||
            (I(length) * (I(3.2) + I(1.25) * max(3., max(before, -r.lo()))))
                    .hi() >= 3)
          return OPEN;
        // First right node target. In this orientation U,V<0
        // immediately before the node and A>=0 at the node.
        if (u.hi() < 0 && A.hi() < 0)
          return NODE;
        if ((u.hi() < 0 || A.lo() > 0) && G.lo() > .80)
          return NODE;
        if (r.hi() < -3)
          return END;
        // At the first zero we require G>=.54. G_xx decreases.
        if (U.hi() < 0 && (sq(A) + 2 * U * (I(27) / 50 - G)).hi() < 0)
          return NODE;
        if (U.hi() < 0 && A.hi() < .16) {
          I M = max(1.5, .5 * r.hi());
          I e = U + M * A;
          if (e.hi() < 0 || (sq(e) + 4 * M * U * (I(4) / 25 - A)).hi() < 0)
            return NODE;
        }
        if ((u.hi() < 0 || A.lo() > 0) && r.lo() > 1.2 && G.lo() > .46)
          return NODE;
        if (r.hi() < -2.4 && G.hi() < .8 && (u.hi() < 0 || A.lo() > 0))
          return END;
        if (u.hi() < 0 && v.lo() > 0 && (5 * u + v).hi() < 0) {
          I g1, a1, b1, u1, dB, dL;
          if (node(true, c, dc, G, A, r, u, -v, dg, da, dr, du, -dv, dlg, g1,
                   a1, b1, u1, dB, dL)) {
            if (debug)
              printf("node G %.4g+-%g A %.4g+-%g b %.4g+-%g U %.4g+-%g dB "
                     "%.4g+-%g dL %.4g+-%g\n",
                     g1.x, g1.r, a1.x, a1.r, b1.x, b1.r, u1.x, u1.r, dB.x, dB.r,
                     dL.x, dL.r);
            if (g1.lo() > .80 || g1.hi() < .45 || a1.lo() > 0 ||
                u1.lo() > -.12 || b1.lo() > 1.4 || b1.hi() < .35)
              return NODE;
            if (g1.hi() < .54 || u1.lo() > -.26 || (u1 - a1).lo() > 0 ||
                a1.lo() > -.16 || b1.hi() < .40 || b1.lo() > 1.20)
              return NODE;
            if ((dB - .5 * dL).hi() < 0 && dL.hi() < 0)
              return HIT;
          }
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h = .334 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        if (u.hi() < 0)
          h = min(h, .063);
        before = r.hi();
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

} // namespace positive_right
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 6);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  positive_right::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                      atoi(argv[5]), jobs);
}
