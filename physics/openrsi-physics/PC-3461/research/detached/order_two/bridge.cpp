// Test the order-two right section. All variations have fixed K and fixed
// initial G²P.
#define PC3461_FACE_SLOPE
#include "../positive_orders/limit_extended.hpp"
#define PC3461_FIXED_K
#include "../zero_divided.cpp"
namespace bridge {
using Vec = std::array<I, 5>;
using namespace orderzero;
constexpr double high = 1. / 256;
using namespace limitextended;
I calc(Vec a, Vec f, I l, I b, I V) {
  // V is minus the global physical mode and is positive on this cut.
  Vec z, d;
  for (int j = 0; j < 5; j++) {
    // First shift to fixed Q in this shot. Then reverse the inward
    // right variation to the orientation in the comparison theorem.
    I w = a[j] + 2 * l * f[j] / b;
    if (j == 1 || j == 2 || j == 4)
      w = -w;
    z[j] = w.x;
    d[j] = I(0, w.r);
  }
  I result(0);
  for (int m = 0; m <= 2; m++) {
    auto &c = (m == 2 ? C2 : m ? C1 : C0);
    I x(0);
    for (int i = 0; i < 5; i++) {
      I u(0), v(0);
      for (int j = 0; j < 5; j++) {
        u = u + c[i][j] * z[j];
        v = v + c[i][j] * d[j];
      }
      x = x + u * (z[i] + 2 * d[i]) + v * d[i];
    }
    result =
        result + (m == 2 ? (I(10) / (-b) - I(19) / 5) * x : (m ? V * x : x));
  }
  return result;
}
#include "axis_node.hpp"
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

      if ((D - 2 * (1 - g) * (P - g)).lo() >= 0)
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
        // The opposing, negative W end was selected by the central flux.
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
        // At the second left W zero: G>.48, b>1.5, A>0 in left coordinates.
        if (u.hi() < 0 && A.lo() > 0)
          return NODE;
        if (A.hi() < 0 || u.hi() < 0) {
          if (G.hi() < .48 || (G.hi() < .52 && r.hi() < 1.5))
            return NODE;
          if (r.hi() < 1.5 && (6 * G - 2 - .5 * sq(r)).hi() < 0)
            return NODE;
        }
        if (r.hi() < -2 && G.hi() < .48 && (G + A).hi() < .48)
          return NODE;
        if (r.hi() < -3)
          return END;
        if (G.lo() > .85 && r.lo() > 2.4 && r.hi() < 2.83 && V.hi() < 2 &&
            U.hi() < 0) {
          I b = -r;
          auto z = calc({dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                        {A, U - b * A * .5, .5 * b * b + 2 - 6 * G,
                         G * V - b * U, 1.5 * b * V - 10 * U},
                        dlg, b, V);
          if (z.hi() < 0)
            return ++gates, HIT;
        }
        if (U.lo() > 0 && V.lo() > 0 && (5 * U - V).lo() > 0) {
          I g1, a1, b1, u1, dB, dL;
          if (node(true, G, A, r, U, V, dg, da, dr, c * du + dc * u,
                   -c * dv - dc * v, dlg, g1, a1, b1, u1, dB, dL)) {
            if (debug)
              printf("node G %.4g+-%g A %.4g+-%g b %.4g+-%g U %.4g+-%g dB "
                     "%.4g+-%g dL %.4g+-%g\n",
                     g1.x, g1.r, a1.x, a1.r, b1.x, b1.r, u1.x, u1.r, dB.x, dB.r,
                     dL.x, dL.r);
            if (g1.hi() < .48 || b1.hi() < 1.5 || a1.hi() < 0)
              return NODE;
            if (b1.hi() < 1.7 && a1.hi() < .025)
              return NODE;
            if (g1.hi() < .85 && b1.hi() < 2.5 && dB.lo() > 0 && dL.lo() > 0)
              return HIT;
          }
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h = .334 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        if (u.hi() < 0)
          h = min(h, .079);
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

} // namespace bridge
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 6);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  bridge::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
