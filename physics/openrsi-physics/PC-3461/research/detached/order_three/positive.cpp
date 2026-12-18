// Positive order three in the central flux orientation. See positive.md.
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"

namespace one {
constexpr double lengthFactor = .42, wWeight = 12;
struct Upper : Test {
  // Trial shots affect only tilts. Every tilt must satisfy the clip.
  double estimate(double g, double q) {
    double lo = 0, hi = 4;
    for (int i = 0; i < 30; i++) {
      double w = (lo + hi) / 2;
      int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
      (n <= 3 ? lo : hi) = w;
    }
    return lo;
  }

  void select(double g, double q) {
    g0 = g;
    q0 = q;
    double h = 1. / 4096;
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

#ifdef PC3461_THREE_CENTERED
      I ai = 2 * I(g.x) * I(q.x) * (1 - I(q.x)) * sq(mid);
      I bgi = 2 * q * (1 - q) * w * (w + (2 * s) * g);
      I bqi = 2 * g * w * ((1 - 2 * q) * w + (2 * t) * q * (1 - q));
      I bwi = 4 * g * q * (1 - q) * w;
      ai = ai + bgi * I(0, g.r) + bqi * I(0, q.r) + bwi * I(0, ax.w.r);
      if (ai.lo() > high || ai.hi() < low)
        return BOUND;
#endif
      if ((D - 2 * (1 - g) * (P - g)).lo() >= 0 ||
          (q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;
      X x;
      // Any two binary-rational constants here define a tangent at fixed K.
#ifdef PC3461_THREE_FLEX
      I a((g.x - .305956) * .25), b((q.x - .282195) * .25);
#else
      I a((g0 - 18. / 59) * .25), b((q0 - 23. / 82) * .25);
#endif
      I tw = -.5 * w * ((1 - g) * a + (1 - 2 * q) * b);
      auto init = [&]<int n>() {
        return initialDir<n>(ax, g * (1 - g) * a, q * (1 - q) * b, tw, mid);
      };
      try {
        x = init.template operator()<12>();
      } catch (Bad &) {
        x = init.template operator()<22>();
      }
      int stage = 0;
      double upperPhase = 1, prev = 0, prevR = 32;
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
        if (H0.hi() <= 0
#ifdef PC3461_THREE_CENTERED
            || (8 * G * H0).lo() > 1
#endif
        )
          return ESCAPE;
        if (G.lo() >= .7421875 && r.lo() > 0 &&
            (12 * G - 4 - sq(r)).lo() >= 0 && A.lo() >= 0)
          return ESCAPE;
        if (G.lo() >= .875 && r.lo() > 0 && r.hi() <= 3 && A.lo() >= 0)
          return ESCAPE;
#ifdef PC3461_THREE_ACCEL
        if (G.lo() >= .667 && r.lo() > 0 && (32 * G - 16 - sq(r)).lo() >= 0)
          return ESCAPE;
        I peak = (16 + sq(I(max(r.hi(), 0.)))) / 32.;
        I M = min(1., max((I(2) / 3.).hi(), peak.hi()));
        if ((2 * sq(G * H0) - ang * sq(M)).lo() > 0) {
#else
        if ((2 * sq(G * H0) - ang).lo() > 0) {
#endif
          I U = c * u, V = -c * v, S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((r * H0 - S).lo() > 0 && (G * S + A * H0).lo() > 0)
            return NODE;
        }
        // Signs of (u,v) in order on any match: ++ -+ -- +- ++ -+ -- +-.
        // Keep the earliest compatible sector, allowing either at a zero.
        while (stage < 8) {
          bool uneg = ((stage + 1) / 2) % 2, vneg = (stage / 2) % 2;
          if (!(uneg ? u.lo() > 0 : u.hi() < 0) &&
              !(vneg ? v.lo() > 0 : v.hi() < 0))
            break;
          ++stage;
        }
        if (stage == 8)
          return NODE;

        // Upper bound on angle in quarter-turns. At each sample,
        // round down over incompatible quadrants.
        double top = max({3., prevR, -r.lo()});
        upperPhase = min(
            8.,
            (I(upperPhase) + I(prev) * (I(3.2) + I(1.25) * top) / 1.57).hi());
        for (int j = min(7, int(upperPhase)); j >= 0; --j) {
          bool uneg = ((j + 1) / 2) % 2, vneg = (j / 2) % 2;
          if (!(uneg ? u.lo() > 0 : u.hi() < 0) &&
              !(vneg ? v.lo() > 0 : v.hi() < 0))
            break;
          upperPhase = j;
        }
        if (upperPhase < double(stage) || (r.hi() <= -3 && upperPhase < 7))
          return NODE;
        // Checks at a decreasing warp on the final lobe in the positive inward
        // shot. See order_two/continuation.md. Requires the global order-three
        // quadrant lower bound.
#ifdef PC3461_THREE_ACCEL
        // Additional sufficient bounds on the last sign sector.
        if (stage == 7 && u.lo() > 0 && r.hi() <= -1.5) {
          I b = -r, U = c * u;
          // b0, g*, d, a, p, L, H, C, cG, cA, cU; see positive.md.
          static constexpr double bounds[][11] = {
              {1.5, .32, .04, .08, .01, 2.5625, 4.125, 12, 34, 35, 24},
              {1.5625, .35, .1, .16, .01, 2.5625, 4.3125, 14, 43, 39, 30},
              {1.625, .35, .1, .16, .01, 2.625, 4.1875, 13, 28, 24, 16},
              {1.6875, .375, .13, .18, .02, 2.6875, 4.3125, 15, 30, 25, 17},
              {1.75, .4, .22, .27, 0, 2.6875, 4.375, 17, 38, 25, 16},
              {1.875, .44, .26, .34, .025, 2.75, 4.4375, 19, 34, 21, 13},
              {2, .44, .26, .34, .025, 2.8125, 4.25, 18, 14, 10, 7},
              {2, .5, .24, .3, .07, 2.8125, 4.625, 24, 48, 30, 16},
              {2.125, .5, .24, .3, .07, 2.875, 4.375, 22, 15, 11, 7}};
          for (auto &[B, gmax, dmax, amax, plus, L, H, C, cg, ca, cu] :
               bounds) {
            if (b.lo() < B || U.lo() <= -dmax || A.hi() >= plus ||
                A.lo() <= -amax ||
                (G + I(max(0., A.hi())) * 2 / B).hi() >= gmax)
              continue;
            I J((L + H) / 2, (H - L) / 2);
            I possible = b * v + J * u;
            if (possible.lo() > 0 || possible.hi() < 0)
              return END;
            I shift = dr / (2 - 6 * G + .5 * b * b);
            I dG = dg + shift * A, dA = da + shift * (U + .5 * r * A),
              dU = du + shift * (r * u - G * v),
              dV = dv + shift * (10 * u - 1.5 * r * v);
            I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
            I Z = up(max(cg * dG.mag(), max(ca * dA.mag(), cu * dPhys.mag())));
            I margin = b * u.mag() * Z;
            if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
              return HIT;
          }
        }
#endif
        if (stage == 7 && A.hi() < 0 && u.lo() > 0 && r.hi() <= -1.5) {
          I U = c * u, b = -r;
          bool wideCut = r.hi() <= -2 && G.hi() <= .364 && A.lo() >= -.609 &&
                         U.lo() >= -.609;
          bool lateCut = r.hi() <= -2.25 && G.hi() <= .5 && A.lo() >= -.179 &&
                         U.lo() >= -.179;
          bool lowCut = G.hi() <= .199 && A.lo() >= -.149 && U.lo() >= -.099;
          if (wideCut || lateCut || lowCut) {
            I J = wideCut   ? I(3.375, .625)
                  : lateCut ? I(3.75, 1.)
                            : I(3.25, .75);
            I possible = b * v + J * u;
            if (possible.lo() > 0 || possible.hi() < 0)
              return END;
            I shift = dr / (2 - 6 * G + .5 * b * b);
            I dG = dg + shift * A, dA = da + shift * (U + .5 * r * A),
              dU = du + shift * (r * u - G * v),
              dV = dv + shift * (10 * u - 1.5 * r * v);
            I lhs = b * dV + J * dU, dPhys = c * dU + dc * u;
            I Z = wideCut || lateCut
                      ? up(max(18. * dG.mag(),
                               max(12. * dA.mag(), 6. * dPhys.mag())))
                      : up(max(32. * dG.mag(),
                               max(24. * dA.mag(), 13. * dPhys.mag())));
            I margin = b * u.mag() * Z;
            if ((lhs - margin).lo() > 0 || (lhs + margin).hi() < 0)
              return HIT;
          }
        }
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
#ifdef PC3461_THREE_FLEX
          {
#else
          if ((b * A).mag() < 2 && (b * b * c * u).mag() < 3) {
#endif
            I shift = dr / (2 - 6 * G + r * r * .5);
            dg = dg + shift * A;
            da = da + shift * (r * A * .5 + c * u);
            du = du + shift * (r * u - G * v);
            dv = dv + shift * (10 * u - 1.5 * r * v);
            double z =
#ifdef PC3461_THREE_FLEX
                max(dg.mag(), max((b * da / 12).mag(),
                                  (b * b * (c * du + dc * u) / 30).mag()));
#else
                max(dg.mag(), max((b * da / 8).mag(),
                                  (b * b * (c * du + dc * u) / 20).mag()));
#endif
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
            lengthFactor / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        prev = h;
        prevR = r.hi();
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
    if (n >= 43) {
      printf("FAILED g%.16g q%.16g w%.16g\n", a.g.x, a.q.x, a.w.x);
      debug = true;
      test(a);
      std::exit(1);
    }
    double bg = a.g.r * (1 + abs(s)), bq = a.q.r * (1 + abs(t)),
           bw = wWeight * a.w.r;
    I &x = bq >= bg && bq >= bw ? a.q : bw >= bg ? a.w : a.g;
    // Exact dyadic bisection, retaining both endpoints.
    double l = x.x - x.r, r = x.x + x.r;
    assert(x.r >= 0x1p-45);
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
    total.depth = max(z.depth, total.depth);
  }
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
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
  assert(0 <= one::low && one::low < one::high && one::high <= .043);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  one::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
#endif
