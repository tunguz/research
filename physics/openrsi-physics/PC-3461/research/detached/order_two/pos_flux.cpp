// Positive inward W selected by central flux, order two.
#ifdef PC3461_POS_PINCH
#include "../positive_orders/limit_extended.hpp"
#endif
#define PC3461_UPPER_PHASE
#define PC3461_UPPER_EARLY
#ifdef PC3461_POS_NODE
#define PC3461_POS_CUT
#endif
#ifdef PC3461_POS_CUT
#define PC3461_SLOPE_STRIP
#define PC3461_FACE_SLOPE
#endif
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"

namespace one {
#ifdef PC3461_POS_CUT
#include "../positive_orders/negative.hpp"
#ifdef PC3461_POS_NODE
#include "pos_flux_node.hpp"
#endif
#ifdef PC3461_POS_PINCH
#include "axis_quad.hpp"
#endif
#ifdef PC3461_POS_AB
constexpr double lengthFactor = .222, wWeight = 16;
#elif defined(PC3461_TWO_SCALED)
constexpr double lengthFactor = .334, wWeight = 128;
#elif defined(PC3461_POS_TAIL)
constexpr double lengthFactor = .29, wWeight = 128;
#else
constexpr double lengthFactor = .36, wWeight = 16;
#endif
#elif defined(PC3461_POS_TINY)
constexpr double lengthFactor = .29, wWeight = 96;
#elif defined(PC3461_UPPER_SHORT)
constexpr double lengthFactor = .34, wWeight = 96;
#else
constexpr double lengthFactor = .42, wWeight = 12;
#endif
struct Upper : Test {
  long gates = 0;
#ifdef PC3461_POS_PINCH
  long first = 0;
#endif
  // Trial shots affect only tilts. Every tilt must satisfy the clip.
  double estimate(double g, double q) {
    double lo = 0, hi = 4;
    for (int i = 0; i < 30; i++) {
      double w = (lo + hi) / 2;
      int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
      (n <= 2 ? lo : hi) = w;
    }
    return lo;
  }

  void select(double g, double q) {
    g0 = g;
    q0 = q;
#ifdef PC3461_POS_PINCH
    double h = g / 4;
#else
    double h = 1. / 4096;
#endif
    auto near = [](double x) {
      return max(-128., min(128., std::round(x * 2048.) / 2048.));
    };
    s = near((estimate(g + h, q) - estimate(g - h, q)) / (2 * h));
    t = near((estimate(g, q + h) - estimate(g, q - h)) / (2 * h));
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

      if (
#ifdef PC3461_POS_LOWER
          g.hi() < 1. / 4096 ||
#endif
          g.lo() >= .25 || P.hi() <= .239 ||
          (P - 2 * g * (1 - g)).hi() <= .142 || w.hi() <= 19. / 32 ||
          (w + g).hi() <= 45. / 64 || (w + 4 * g).lo() >= 21. / 8 ||
          (q - (1 - q) * g * g * g).hi() <= 0 ||
          (D - 2 * (1 - g) * (P - g)).lo() >= 0)
        return BOUND;
#ifdef PC3461_POS_CUT
      X x = Series::initialDir<22>(ax, -g / 16, -3 * q * (1 - q) / 16,
                                   (2 - 3 * q) * w / 16, tilt, s, t);
#else
      X x;
      // Any two binary-rational constants here define a tangent at fixed K.
      I a((g0 - 12. / 41) * .25), b((q0 - 17. / 58) * .25);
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
      int stage = 0;
#ifdef PC3461_POS_PINCH
      bool leftCut = false;
#endif
#ifdef PC3461_UPPER_PHASE
      bool noPair = true;
#ifdef PC3461_POS_ANGLE
      double tauV = 0, tauU = 4, lastH = 0, lastR = 32;
#endif
#endif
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

        // Signs of (u,v) in order on any match: ++ -+ -- +- ++ -+.
        // Keep the earliest compatible sector, allowing either at a zero.
        while (stage < 6) {
          bool uneg = ((stage + 1) / 2) % 2, vneg = (stage / 2) % 2;
          if (!(uneg ? u.lo() > 0 : u.hi() < 0) &&
              !(vneg ? v.lo() > 0 : v.hi() < 0))
            break;
          ++stage;
        }
        if (stage == 6)
          return NODE;
#ifdef PC3461_UPPER_PHASE
#ifdef PC3461_POS_ANGLE
        I angleBound =
            I(lastH) * (I(3.2) + 1.25 * I(max({3., lastR, -r.lo()})));
        tauV = min(4., (I(tauV) + angleBound).hi());
        tauU = min(4., (I(tauU) + angleBound).hi());
        if (r.hi() <= -3 && (tauV < 3.14 || tauU < 3.14))
          return NODE;
        if (tauV < 3.14 && v.lo() > 0) {
          tauV = 0;
#ifdef PC3461_POS_PINCH
          // Record the positive form on the initial lobe. A later sample
          // on this lobe may then force the first node high enough.
          if (!leftCut && G.lo() > .65 && r.hi() < -2.35 && A.lo() > 0 &&
              A.hi() < .17 && u.hi() < 0 && (c * u).hi() < .14) {
            I b = -r, U = c * u, V = -c * v;
            I z = calc({dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                       {A, U - b * A * .5, .5 * b * b + 2 - 6 * G,
                        G * V - b * U, 1.5 * b * V - 10 * U},
                       dlg, b, -V);
            if (z.lo() > 0)
              leftCut = true;
          }
          if (leftCut && G.lo() > .82 && r.hi() < -1.9)
            return ++first, HIT;
#endif
          if (u.hi() < 0)
            tauU = 0;
        }
        if (tauU < 3.14 && u.hi() < 0) {
          tauU = 0;
#if defined(PC3461_POS_CAP)
          I b = -r, B = 2 - 6 * G + .5 * b * b;
          if ((b.lo() >= 2 && (10 * B - 7 * (2 - .25 * b * b)).lo() >= 0) ||
              b.lo() > 2.83)
            return NODE;
#elif defined(PC3461_POS_PHASE)
          I b = -r, B = 2 - 6 * G + .5 * b * b;
          if ((b.lo() >= 2 && B.lo() >= 1) || (b.lo() > 2.2 && B.lo() > .8) ||
              (b.lo() > 2.4 && B.lo() > .7) || (b.lo() > 2.6 && B.lo() > .6) ||
              b.lo() > 2.83)
            return NODE;
#endif
        }
#endif
#ifdef PC3461_POS_CAP
        if (r.hi() <= -1) {
          I b = -r, B = 2 - 6 * G + .5 * b * b, x = 2 - .25 * b * b;
#ifdef PC3461_POS_AB
          if (b.lo() > 2.83 || (b.lo() >= 2 && (8 * B - 5 * x).lo() >= 0) ||
              (b.lo() >= 1.125 && (3 * B - 2 * x).lo() >= 0) ||
              (16 * B - 11 * x).lo() >= 0) {
            if (tauV < 3.14 || tauU < 3.14)
              return NODE;
#else
          if (b.lo() > 2.83 || (b.lo() >= 2 && (10 * B - 7 * x).lo() >= 0) ||
              (b.lo() > 1.6 && (4 * B - 3 * x).lo() >= 0) ||
              (B - x).lo() >= 0) {
#endif
            if (u.lo() >= 0 || v.hi() <= 0 || (b * v + 6 * u).lo() > 0 ||
                (b * v + 2 * u).hi() < 0)
              return END;
          }
        }
        if (A.hi() < 0 && u.lo() > 0 && v.hi() < 0 && r.hi() < 0) {
          I b = -r, B = 2 - 6 * G + .5 * b * b;
          if (B.lo() > 0) {
            for (double z : {4., 4.25, 4.5, 4.75, 5., 5.5, 6., 6.5, 7.}) {
              if ((b * v + z * u).hi() < 0 &&
                  ((3 * z - 10) * b * b + (2 - (6 + z) * G) * z).lo() > 0)
                return NODE;
            }
          }
        }
#endif
        noPair = noPair && v.lo() > 0;
        if (noPair && r.hi() <= -3)
          return NODE;
#endif
#ifdef PC3461_POS_NODE
        // The sample lies between the first and second nodes.
        if (v.hi() < 0 && u.lo() > 0 && (3 * u + v).lo() > 0 && G.hi() > .50 &&
            r.r < .075 && A.r < .04 && A.x < -.05) {
          I gs, as, bs, us, db, dl;
          if (node(false, I(1), I(0), G, A, r, c * u, -c * v, dg, da, dr,
                   c * du + dc * u, -c * dv - dc * v, dlg, gs, as, bs, us, db,
                   dl)) {
            if (debug)
              printf("node G %.4g+-%g A %.4g+-%g b %.4g+-%g U %.4g+-%g dB "
                     "%.4g+-%g dL %.4g+-%g\n",
                     gs.x, gs.r, as.x, as.r, bs.x, bs.r, us.x, us.r, db.x, db.r,
                     dl.x, dl.r);
            if (gs.lo() > .54 && gs.hi() < .80 && bs.lo() > .40 &&
                bs.hi() < 1.20 && as.hi() < -.16 && us.hi() < -.26 &&
                (us - as).hi() < 0 &&
#ifdef PC3461_POS_AB
                (db - .5 * dl).hi() < 0 &&
#else
                db.hi() < 0 &&
#endif
                dl.lo() > 0)
              return ++gates, HIT;
          }
        }
#endif
#ifdef PC3461_UPPER_EARLY
        if (stage >= 4 && r.hi() <= -2 && u.hi() < 0 && A.lo() > 0) {
          I U = c * u, b = -r, B = 2 - 6 * G + r * r * .5;
          if (B.hi() <= 0)
            return END;
          if ((v + 3 * u).lo() > 0 && r.hi() <= -2.25)
            return END;
#ifdef PC3461_POS_CUT
          I V = -c * v;
          if (b.lo() >= 2.25 && G.lo() > .60 && A.hi() < .24 && U.hi() < .18 &&
              fixedK::positive(
                  {dg, da, -dr, c * du + dc * u, -c * dv - dc * v},
                  {A, U - b * A * .5, B, G * V - b * U, 1.5 * b * V - 10 * U},
                  dlg, b))
            return HIT;
#endif
          bool large = r.hi() <= -2.25 && A.hi() <= .229 && U.hi() <= .229;
          bool small = A.hi() <= .149 && U.hi() <= .139 && (-c * v).hi() <= .54;
          if ((B - r * r * .25).lo() >= 0 && (large || small)) {
            I J = large ? I(3.6875, .8125) : I(3.75, 1.);
            I possible = b * v + J * u;
            if (possible.lo() > 0 || possible.hi() < 0)
              return END;
            I shift = dr / B;
            I dG = dg + shift * A, dA = da + shift * (U + .5 * r * A),
              dU = du + shift * (r * u - G * v),
              dV = dv + shift * (10 * u - 1.5 * r * v);
            I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
            I Z = large ? up(max(36. * dG.mag(),
                                 max(32. * dA.mag(), 14. * dPhys.mag())))
                        : up(max(60. * dG.mag(),
                                 max(54. * dA.mag(), 25. * dPhys.mag())));
            I margin = b * u.mag() * Z;
            if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
              return HIT;
          }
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
            // The absolute version of the cap tangent test accepts either
            // sign.
            if ((lhs - I(12) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h =
#ifdef PC3461_POS_PINCH
            (g0 < .000125 ? .21875 : .296875)
#elif defined(PC3461_POS_LOWER)
            .31
#elif defined(PC3461_POS_FAST)
            (ax.g.r >= 0x1p-18 ? .31 : lengthFactor)
#else
            lengthFactor
#endif
            / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
#ifdef PC3461_POS_NODE
        if (v.hi() < 0 && u.lo() > 0 && (5 * u + v).lo() > 0)
          h = min(h, .091);
#endif
        if (!(h > 0 && h < 1))
          throw Bad{};
#ifdef PC3461_UPPER_PHASE
#ifdef PC3461_POS_ANGLE
        lastR = r.hi();
        lastH = h;
#endif
        noPair = noPair && ((I(3) + r.mag()) * h).hi() <= 1.375;
#endif
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};
using ActualTest = Upper;
struct Stats : ActualTest {
  long count[6]{};
  int depth = 0;
  void cover(orderzero::Axis a, int n = 0) {
    int b = test(a);

    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
#ifdef PC3461_POS_AB
    if (n >= 72) {
#else
    if (n >= 43) {
#endif
      printf("FAILED g%.16g q%.16g w%.16g\n", a.g.x, a.q.x, a.w.x);
      debug = true;
      test(a);
      std::exit(1);
    }
#ifdef PC3461_POS_PINCH
    double bg = 1.5 * a.g.r, bq = (.09375 + 128 * a.q.r) * a.q.r,
           bw = 4 * a.w.r;
#elif defined(PC3461_POS_LOWER)
    double bg = a.g.r, bq = (.0625 + 128 * a.q.r) * a.q.r, bw = 3 * a.w.r;
#elif defined(PC3461_POS_AB)
    double bg = 3 * a.g.r, bq = (.0625 + 128 * a.q.r) * a.q.r, bw = 3 * a.w.r;
#elif defined(PC3461_POS_LITE)
  double bg = 3 * a.g.r, bq = a.q.r, bw = 3 * a.w.r;
#else
  double bg = a.g.r * (1 + abs(s)), bq = a.q.r * (1 + abs(t)),
         bw = wWeight * a.w.r;
#endif
    I &x = bq >= bg && bq >= bw ? a.q : bw >= bg ? a.w : a.g;
    // Exact dyadic bisection, retaining both endpoints.
    double l = x.x - x.r, r = x.x + x.r;
#ifdef PC3461_POS_AB
    assert(x.r >= 0x1p-45);
#endif
    x.r /= 2;
    x.x -= x.r;
    assert(x.x - x.r == l && (x.x + 2 * x.r) + x.r == r);
    cover(a, n + 1);
    x.x += 2 * x.r;
    cover(a, n + 1);
  }
};

void run(int g0, int g1, int q0, int q1, int jobs) {
#ifdef PC3461_POS_PINCH
  assert(0 <= g0 && g0 < g1 && g1 <= 2 && 0 <= q0 && q0 < q1 && q1 <= 2048);
  assert(high <= 1. / 8192);
#else
  assert(0 <= g0 && g0 < g1 && g1 <= 128 && 0 <= q0 && q0 < q1 && q1 <= 128);
#endif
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
#ifdef PC3461_POS_PINCH
            Axis{I((i + .5) / 8192, 1. / 16384), I((j + .5) / 2048, 1. / 4096), w});
#else
            Axis{I((i + .5) / 128, 1. / 256), I((j + .5) / 128, 1. / 256), w});
#endif
      }
  std::vector<Stats> stats(work.size());
  for (size_t i = 0; i < work.size(); i += 56) {
    Upper a;
    a.select(work[i].g.x, work[i].q.x);
    assert(abs(a.s) <= 128 && abs(a.t) <= 128);
    for (int j = 0; j < 56; j++)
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
#ifdef PC3461_POS_PINCH
    total.first += z.first;
#endif
    total.depth = max(z.depth, total.depth);
  }
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
#ifdef PC3461_POS_NODE
#ifdef PC3461_POS_PINCH
  printf("FIRST %ld ", total.first);
#endif
  printf("NODES %ld\n", total.gates);
#endif
  printf("PASS %2d %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld\n",
         g0, g1, q0, q1, work.size(), c[0], c[1], c[2], c[3], c[4], c[5],
         total.depth, total.steps);
  fflush(stdout);
}

} // namespace one
#ifndef PC3461_UPPER_LIBRARY
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 8);
  one::low = atof(argv[6]);
  one::high = atof(argv[7]);
  assert(0 <= one::low && one::low < one::high && one::high <= .042);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  one::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
#endif
