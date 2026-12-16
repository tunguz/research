// Flux orientation for order two from the negative inward W end.
// Reuse the order-one interval integrator and initial series from one.cpp.
#ifdef PC3461_TWO_BRIDGE
#define PC3461_SLOPE_STRIP
#define PC3461_FACE_SLOPE
#include "../positive_orders/limit_extended.hpp"
#endif
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"
namespace one {
#ifdef PC3461_TWO_BRIDGE
using Vec = std::array<I, 5>;
#include "axis_node.hpp"
#include "axis_quad.hpp"
#endif
double estimate2(double g, double q) {
  double lo = 0, hi = 4;
  for (int i = 0; i < 30; i++) {
    double w = (lo + hi) / 2;
    int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
    (n <= 2 ? lo : hi) = w;
  }
  return lo;
}
struct AxisTest : Test {
  long gates = 0, conditional = 0;
  bool fine() const {
    return g0 == 1. / 256 && q0 > 98. / 128 && q0 < 100. / 128;
  }
  void select2(double g, double q) {
    g0 = g;
    q0 = q;
    double h = 1. / 4096;
    auto near = [](double x) {
      return max(-128., min(128., std::round(x * 2048.) / 2048.));
    };
    s = near((estimate2(g + h, q) - estimate2(g - h, q)) / (2 * h));
    t = near((estimate2(g, q + h) - estimate2(g, q - h)) / (2 * h));
  }
  int test(Axis ax) {
    try {
      auto [g, q, w] = ax;
      I tilt = s * (I(g.x) - g0) + t * (I(q.x) - q0);
      I mid = I(w.x) + tilt;
      w = w + s * (g - g0) + t * (q - q0);
      I P = (1 - q) * w, D = q * w;
      if (w.hi() <= 0 || w.lo() >= 48)
        return BOUND;
      I ang = 2 * g * q * (1 - q) * w * w;
      if (ang.lo() > high || ang.hi() < low || (8 * g * g * P).lo() > 1 ||
          (g / 2 + 3 * P / 16 + D / 48).lo() > 1)
        return BOUND;

      if ((D - 2 * (1 - g) * (P - g)).hi() <= 0)
        return BOUND;
      if ((q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;
#ifdef PC3461_TWO_BRIDGE
      X x = Series::initialDir<22>(ax, -g / 16, -3 * q * (1 - q) / 16,
                                   (2 - 3 * q) * w / 16, tilt, s, t);
      bool witness = false, ruled = false;
#else
      X x;
      // Any two binary-rational constants here define a tangent at fixed K.
      I a((g0 - .2728) * .25), b((q0 - .3241) * .25);
      I tw = -.5 * w * ((1 - g) * a + (1 - 2 * q) * b);
      auto init = [&]<int n>() {
        return initialDir<n>(ax, g * (1 - g) * a, q * (1 - q) * b, tw, mid);
      };
      try {
        x = init.template operator()<12>();
      } catch (Bad &) {
        x = init.template operator()<22>();
      }
#endif
      int phase = 0;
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

        I H0 = G * (2 * G * (1 - G) + r * A + c * u) - sq(A);
        if (H0.hi() <= 0)
          return ESCAPE;
        if (G.lo() >= .7421875 && r.lo() > 0 &&
            (12 * G - 4 - sq(r)).lo() >= 0 && A.lo() >= 0)
          return ESCAPE;
        if (G.lo() >= .875 && r.lo() > 0 && r.hi() <= 3 && A.lo() >= 0)
          return ESCAPE;
        if ((2 * sq(G * H0) - ang).lo() > 0) {
          I U = c * u, V = -c * v, S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((r * H0 - S).lo() > 0 && (G * S + A * H0).lo() > 0)
            return NODE;
        }
        // At order two (u,v) are in quadrants ++ -+ -- +- ++ -+.
        // Impossible phases are skipped. At an interval sign ambiguity
        // either adjoining quadrant remains a possibility.
        while (phase < 6) {
          bool sameU = phase == 0 || phase == 3 || phase == 4;
          bool sameV = phase != 2 && phase != 3;
          if ((sameU ? u.hi() >= 0 : u.lo() <= 0) &&
              (sameV ? v.hi() >= 0 : v.lo() <= 0))
            break;
          ++phase;
        }
        if (phase >= 6)
          return NODE;
#ifdef PC3461_TWO_BRIDGE
        I U = c * u, V = -c * v;
        // V>0 locates the middle lobe unambiguously. Witness means
        // that the node alternative of bridge.cpp is excluded at any
        // exception, so the right cut must exist.
        if (A.lo() > 0 && U.lo() > 0 && V.lo() > 0 && G.lo() > .65 &&
            r.hi() < -2.5)
          witness = true;
        if (!witness && V.lo() > 0 && U.lo() > 0 && G.hi() > .4 &&
            r.lo() < -1. && V.x < 3.2 * U.x) {
          I Gs, As, bs, Us, dbs, dls;
          if (node(false, G, A, r, U, V, dg, da, dr, c * du + dc * u,
                   -c * dv - dc * v, dlg, Gs, As, bs, Us, dbs, dls)) {
            if (debug)
              printf("node G %.4g+-%.3g A %.4g+-%.3g b %.4g+-%.3g db "
                     "%.4g+-%.3g dl %.4g+-%.3g\n",
                     Gs.x, Gs.r, As.x, As.r, bs.x, bs.r, dbs.x, dbs.r, dls.x,
                     dls.r);
            if (Gs.lo() > .48 && As.lo() > 0 &&
                (As.lo() > .025 || bs.lo() > 1.7) && bs.lo() > 1.5 &&
                Us.lo() > 0 &&
                ((dbs.lo() > 0 && dls.hi() < 0) || bs.lo() > 2.5 ||
                 Gs.lo() > .85)) {
              witness = true;
              if (bs.hi() < 2.40 && (.5 * bs * bs + 2 - 6 * Gs).hi() < 0)
                ruled = true;
            }
          }
        }
        if (ruled)
          return ++conditional, NODE;
        if (witness) {
          // A rising point with decreasing negative curvature behind
          // the second W zero bounds the height of every later peak.
          if (V.hi() < 0 && U.hi() < 0 && A.lo() > 0 && G.hi() < .85 &&
              (sq(A) + 2 * U * (I(17) / 20 - G)).hi() < 0)
            return ++conditional, NODE;
          if ((V.lo() > 0 || U.lo() > 0 || (A.lo() > 0 && G.hi() < .85)) &&
              r.hi() < -2.83)
            return ++conditional, NODE;
          if ((U.lo() > 0 || (V.hi() < 0 && G.hi() < .85)) && A.lo() > 0 &&
              r.lo() > -2.40 && (.5 * r * r + 2 - 6 * G).hi() < 0)
            return ++conditional, NODE;
          if (G.lo() > .65 && r.hi() < -2.35 && A.lo() > 0 && A.hi() < .17 &&
              U.lo() > 0 && U.hi() < .14) {
            I b = -r;
            I z = calc({dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                       {A, U - b * A * .5, .5 * b * b + 2 - 6 * G,
                        G * V - b * U, 1.5 * b * V - 10 * U},
                       dlg, b, -V);
            if (z.lo() > 0)
              return ++gates, HIT;
          }
        }
#endif
#ifdef PC3461_TWO_BRIDGE
        if (phase == 5 && V.hi() < 0 && U.hi() < 0) {
          // j=V/U>2.4/max(1.5,b), b=-r.
          if ((-r * V - (I(12) / 5) * U).lo() > 0 &&
              (1.5 * V - (I(12) / 5) * U).lo() > 0)
            return END;
          if (A.hi() < 0 && (.5 * r * r + 2 - 6 * G).lo() > 0)
            for (double z : {2., 2.5, 3., 3.5, 4., 5., 6.})
              if ((-10 - 2.5 * z * r - z * z * G).lo() > 0 &&
                  (V - z * U).hi() < 0)
                return END;
        }
#endif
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
            // The absolute version of the cap tangent test accepts either sign.
            if ((lhs - I(12) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
#ifdef PC3461_TWO_BRIDGE
        double h = (fine() ? .29 : .334) /
#else
        double h = (g0 < .0625 ? .34 : .42) /
#endif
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
struct Job {
  Axis box;
  Tilt tilt;
  int start;
};
struct Stats : AxisTest {
  std::vector<Job> *queue = nullptr;
  long count[6]{};
  int depth = 0;
  void cover(orderzero::Axis a, int n = 0) {
    if (queue && n == 18) {
      queue->push_back({a, static_cast<Tilt &>(*this), n});
      return;
    }
    int b = test(a);

    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
    if (n >= 43) {
      printf("FAILED g%.16g q%.16g w%.16g\n", a.g.x, a.q.x, a.w.x);
      debug = true;
      test(a);
      std::exit(1);
    }
    double bg = a.g.r * (1 + abs(s)), bq = a.q.r * (1 + abs(t)),
#ifdef PC3461_TWO_BRIDGE
           bw = (fine() ? 92 : 32) * a.w.r;
#else
           bw = 12 * a.w.r;
#endif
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
    AxisTest a;
    a.select2(work[i].g.x, work[i].q.x);
    assert(abs(a.s) <= 128 && abs(a.t) <= 128);
    for (int j = 0; j < 56; j++)
      static_cast<Tilt &>(stats[i + j]) = a;
  }
  const size_t roots = work.size();
  std::vector<Job> pending;
  if (jobs > 1 && work.size() == 56) {
    for (size_t i = 0; i < roots; ++i) {
      stats[i].queue = &pending;
      stats[i].cover(work[i]);
      stats[i].queue = nullptr;
    }
    stats.resize(roots + pending.size());
  }
  bool queued = jobs > 1 && roots == 56;
  std::atomic_size_t index{0};
  std::vector<std::thread> pool;
  for (int i = 0; i < jobs; i++)
    pool.emplace_back([&] {
      checkEnvironment();
      for (;;) {
        auto j = index++;
        if (queued) {
          if (j >= pending.size())
            return;
          auto &item = pending[j];
          static_cast<Tilt &>(stats[roots + j]) = item.tilt;
          stats[roots + j].cover(item.box, item.start);
        } else {
          if (j >= work.size())
            return;
          stats[j].cover(work[j]);
        }
      }
    });
  for (auto &t : pool)
    t.join();
  Stats total;
  for (auto &z : stats) {
    for (int j = 0; j < 6; j++)
      total.count[j] += z.count[j];
    total.steps += z.steps;
    total.conditional += z.conditional;
    total.gates += z.gates;
    total.depth = max(z.depth, total.depth);
  }
#ifdef PC3461_TWO_BRIDGE
  printf("BRIDGE %ld %ld\n", total.conditional, total.gates);
#endif
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
  printf("PASS %2d %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld\n",
         g0, g1, q0, q1, work.size(), c[0], c[1], c[2], c[3], c[4], c[5],
         total.depth, total.steps);
  fflush(stdout);
}

} // namespace one
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 8);
  one::low = atof(argv[6]);
  one::high = atof(argv[7]);
  assert(0 <= one::low && one::low < one::high && one::high <= .04);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  one::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
