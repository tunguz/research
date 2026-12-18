// Test the two order-one end sections. All variations have fixed K and fixed
// initial G²P.
#define PC3461_SLOPE_STRIP
#define PC3461_FACE_SLOPE
#define PC3461_GATE_TEST
#include "limit_extended.hpp"
#include "one.cpp"
namespace one {
using Vec = std::array<I, 5>;
bool rev = false;
using namespace limitextended;
I calc(Vec a, Vec f, I l, I b, I V) {
  // V is minus the global physical mode. Its positive part belongs to
  // the interval V if V.x > -V.r. Otherwise the C1 contribution is zero.
  Vec z, d;
  for (int j = 0; j < 5; j++) {
    // First shift to fixed Q in this shot. Then reverse the inward
    // right variation to the orientation in the comparison theorem.
    I w = a[j] + 2 * l * f[j] / b;
    if (rev && (j == 1 || j == 2 || j == 4))
      w = -w;
    z[j] = w.x;
    d[j] = I(0, w.r);
  }
  I result(0);
  for (int m = 0; m <= 2; m++) {
    if (m == 1 && V.x <= -V.r)
      continue;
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
    result = result + (m == 2 ? (I(10) / (rev ? -b : b) - I(19) / 5) * x
                              : (m ? V * x : x));
  }
  return result;
}
struct Gate : Series, Tilt {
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

      if (!rev && (q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;
      X x = Series::initialDir<22>(ax, -g / 16, -3 * q * (1 - q) / 16,
                                   (2 - 3 * q) * w / 16, tilt, s, t);
      bool had_node = false, had_peak = false, had_final = false;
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
        if (!rev) {
          if (G.lo() >= .875 && r.lo() > 0 && r.hi() <= 3 && A.lo() >= 0)
            return ESCAPE;
          if ((2 * sq(G * H) - ang).lo() > 0) {
            I U = c * u, V = -c * v,
              S = 2 * G * (A + r * U) + G * G * V - A * U;
            if ((r * H - S).lo() > 0 && (G * S + A * H).lo() > 0)
              return NODE;
          }
        }
        if (rev && u.hi() < 0 && v.lo() > 0 && A.lo() > 0)
          return NODE;
        I U = c * u, V = -c * v;
        // The left sweep assumes the opposite cut has been reached in
        // the other orientation. Both rejections precede that cut.
        if (!rev &&
            (v.lo() > 0 || U.lo() > 0 || (A.lo() > 0 && G.hi() < .85)) &&
            r.hi() < -2.83)
          return NODE;
        if (!rev && (U.lo() > 0 || (v.hi() < 0 && G.hi() < .85)) &&
            A.lo() > 0 && r.lo() > -2.4 && (.5 * r * r + 2 - 6 * G).hi() < 0)
          return NODE;
        // The cuts need only straddle the final zero of U.
        if (G.lo() > .65 && (!rev || v.lo() > 0) &&
            (rev ? r.lo() > 2.4 : r.hi() < -2.35)) {
          I b = -r;
          auto z = calc({dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                        {A, U - b * A * .5, .5 * b * b + 2 - 6 * G,
                         G * V - b * U, 1.5 * b * V - 10 * U},
                        dlg, b, rev ? V : -V);
          if (!rev && A.lo() > 0 && A.hi() < .17 && U.lo() > 0 &&
              U.hi() < .14 && b.lo() > 2.35 && z.lo() > 0)
            return ++gates, HIT;
          if (rev && G.lo() > .85 && r.lo() > 2.4 && r.hi() < 2.83 &&
              V.hi() < 2 && U.hi() < 0 && z.hi() < 0)
            return ++gates, HIT;
          if (debug)
            printf("sign %.6g +-%.3g\n", z.x, z.r);
        }
        if (had_node && v.lo() >= 0)
          return NODE;
        if (had_final && u.hi() <= 0)
          return NODE;
        if (v.hi() < 0)
          had_node = true;
        if (u.hi() < 0)
          had_peak = true;
        if ((had_node || had_peak) && u.lo() > 0)
          had_final = true;
        if (had_final && v.lo() >= 0)
          return NODE;

        if (r.hi() <= -3) {
          I val = -r * v - I(-4, 2) * u;
          if (val.lo() > 0 || val.hi() < 0 || u.hi() <= 0 || v.lo() >= 0)
            return END;
        }
        if (r.hi() <= -4) {
          I b = -r, H(-3.5, .5);
          I val = b * v - H * u;
          if (val.lo() > 0 || val.hi() < 0 || u.hi() <= 0 || v.lo() >= 0)
            return END;
          // Compare at fixed b rather than fixed elapsed time.
          {
            I shift = dr / (2 - 6 * G + r * r * .5);
            dg = dg + shift * A;
            da = da + shift * (r * A * .5 + c * u);
            du = du + shift * (r * u - G * v);
            dv = dv + shift * (10 * u - 1.5 * r * v);
            double z =
                max(dg.mag(), max((b * da / 12).mag(),
                                  (b * b * (c * du + dc * u) / 30).mag()));
            I lhs = b * dv - H * du;
            if (debug)
              printf("tangent %.5g +-%g rhs %.5g\n", lhs.x, lhs.r,
                     12 * u.mag() * z);
            // Here both inward initial curvatures must be negative.
            if ((lhs - I(12) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;

        double h = .334 /

                   (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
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
      printf("tilts %g %g / w%.16g\n", s, t,
             a.w.x + s * (a.g.x - g0) + t * (a.q.x - q0));
      debug = true;
      test(a);
      std::exit(1);
    }

    double bg = a.g.r * (rev ? 4 : (1 + abs(s))),
           bq = a.q.r * (rev ? 20 : (1 + abs(t))), bw = (rev ? 1 : 12) * a.w.r;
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
  int N = rev ? 1024 : 128;
  int stride = rev ? 131 : 56;
  for (int i = g0; i < g1; i++)
    for (int j = q0; j < q1; j++)
      for (int k = -1; k < stride - 1; k++) {

        I w = k == -1           ? I(-.5, .5)
              : k == stride - 2 ? I(32.5, 16.5)
              : rev    ? (k < 128 ? I((k + .5) / 32, 1. / 64) : I(10, 6))
              : k < 48 ? I((k + .5) / 32, 1. / 64)
              : k < 53 ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                       : I(10, 6);
        work.push_back(
            Axis{I((i + .5) / N, .5 / N), I((j + .5) / N, .5 / N), w});
      }
  std::vector<Stats> stats(work.size());
  for (size_t i = 0; i < work.size(); i += stride) {
    Tilt a;
    if (rev)
      a = Tilt{work[i].g.x, work[i].q.x, -5., -25.};
    else
      a.select(work[i].g.x, work[i].q.x);

    assert(abs(a.s) <= 128 && abs(a.t) <= 128);
    for (int j = 0; j < stride; j++)
      static_cast<Tilt &>(stats[i + j]) = a;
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
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
  printf("PASS %2d %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld "
         "%8ld\n",
         g0, g1, q0, q1, work.size(), c[0], c[1], c[2], c[3], c[4], c[5],
         total.depth, total.steps, total.gates);
  fflush(stdout);
}

} // namespace one
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 7);
  one::rev = atoi(argv[6]) > 0;
  one::low = 0;
  one::high = 1. / 1024;
  assert(0 <= one::low && one::low < one::high && one::high <= .04);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  one::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
