// Order three. Use the middle zero by default, central flux only in the
// PC3461_THREE_FLUX mode. See middle.md and flux.md.
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"

namespace one {
#ifdef PC3461_THREE_SECTION
constexpr double lengthFactor = .31, wWeight = 24;
#elif defined(PC3461_THREE_SHORT)
constexpr double lengthFactor = .31, wWeight = 108;
#elif defined(PC3461_MIDDLE_POSITIVE)
constexpr double lengthFactor = .42, wWeight = 12;
#else
constexpr double lengthFactor = .37, wWeight = 12;
#endif
struct Middle : Test {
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

      // Second enclosure of K, by differentiation in the tilted inputs.
      I ai = 2 * I(g.x) * I(q.x) * (1 - I(q.x)) * sq(mid);
      I bgi = 2 * q * (1 - q) * w * (w + (2 * s) * g);
      I bqi = 2 * g * w * ((1 - 2 * q) * w + (2 * t) * q * (1 - q));
      I bwi = 4 * g * q * (1 - q) * w;
      ai = ai + bgi * I(0, g.r) + bqi * I(0, q.r) + bwi * I(0, ax.w.r);
      if (ai.lo() > high || ai.hi() < low)
        return BOUND;
#ifdef PC3461_THREE_FLUX
      // Central flux is a separate orientation, without a middle-zero test.
      if ((q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;
#elif defined(PC3461_MIDDLE_POSITIVE)
      if ((D - 2 * (1 - g) * (P - g)).lo() >= 0)
        return BOUND;
#elif defined(PC3461_MIDDLE_NEGATIVE)
      if ((D - 2 * (1 - g) * (P - g)).hi() <= 0)
        return BOUND;
#endif
#ifdef PC3461_THREE_EDGE
      // This mode presupposes the independent strip proof on the full band.
      if (w.hi() <= .6875 || w.lo() >= .9375)
        return BOUND;
      I ratio = 2 * q * (1 - q) * sq(w);
      if (ratio.hi() <= .09375 || ratio.lo() >= .375)
        return BOUND;
#endif
#ifdef PC3461_THREE_STRIP
      // Sufficient for the strip theorem only. In this mode even a strict
      // derivative test must be subdivided unless the input is confined.
      if (w.lo() > .6875 && w.hi() < .9375) {
        I ratio = 2 * q * (1 - q) * sq(w);
        if (ratio.lo() > .09375 && ratio.hi() < .375)
          return BOUND;
      }
#endif
      X x;
      // Any two binary-rational constants here define a tangent at fixed K.
      I a((g.x - 18. / 59) * .25), b((q.x - 23. / 82) * .25);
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
#ifndef PC3461_THREE_FLUX
      bool onNegative = false;
#ifdef PC3461_THREE_CURVATURE
      bool concave = false, convex = false;
#endif
#ifdef PC3461_MIDDLE_POSITIVE
      double earlierG = 0, gap = 10;
#endif
      double lastH = 0, lastR = 0;
#endif
      double elapsed = 0;
      bool tracked = true;
      int flips = 0;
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
        if (H0.hi() <= 0 || (8 * G * H0).lo() > 1)
          return ESCAPE;
#ifdef PC3461_THREE_FLUX
#include "flux.hpp"
#else
#ifdef PC3461_MIDDLE_POSITIVE
        // If the lower warp bound is m, then r_s >= -B-r^2/2
        // for B=max(0,2-6m) on a concave bracket of the middle zero.
        if (u.lo() > 0 && v.hi() < 0) {
          earlierG = G.lo();
          gap = 0;
        }
        if (u.lo() > 0 && v.lo() > 0 && gap < 1 && r.hi() < 0) {
          I B = max(0., (2 - 6 * I(min(G.lo(), earlierG))).hi());
          I T(gap), denom = 1 - B * T * T / 4;
          if (denom.lo() > 0 && (r * denom + B * T).hi() < 0)
            return NODE;
        }
#endif
#ifdef PC3461_THREE_CURVATURE
        // On a - to + bracket of the middle node, u/Q increases
        // then decreases. Thus strict u > 0 at both cuts controls
        // curvature throughout the bracket.
        if (u.lo() > 0) {
          if (v.hi() < 0) {
            concave |= c.hi() < 0 && G.lo() > .334;
            convex |= c.lo() > 0 && G.hi() < .333 && r.hi() < 0;
          }
          if (v.lo() > 0 && ((concave && G.lo() > .334 && r.hi() < 0) ||
                             (convex && G.hi() < .333)))
            return NODE;
        }
#endif
        // With v negative and later positive, the middle zero
        // must be between those samples. Every step needs r < 0
        // for this orientation exclusion, including any endpoints.
        if (onNegative && (I(lastR) + 4 * I(lastH)).hi() >= 0 &&
            (r + 2.25 * I(lastH)).hi() >= 0)
          onNegative = false;
        if (onNegative && v.lo() > 0)
          return NODE;
        if (v.hi() < 0)
          onNegative = true;
#endif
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
        // Keep exact zero counts while consecutive definite signs
        // sample v less than .81 units of elapsed time apart.
        if (elapsed >= .81)
          tracked = false;
        if (tracked) {
          if (v.lo() > 0 || v.hi() < 0) {
            if ((v.hi() < 0) != bool(flips % 2))
              flips++;
            elapsed = 0;
          }
          if (r.hi() <= -3 && flips <= 1)
            return NODE;
        }
#ifdef PC3461_MIDDLE_POSITIVE
#include "positive_return.hpp"
#endif
#include "middle_return.hpp"
        if (stage >= 6 && r.hi() <= -2 && u.lo() > 0 && A.lo() > 0 &&
            c.lo() > 0) {
          I U = c * u, b = -r, B = 2 - 6 * G + r * r * .5;
          if (B.hi() <= 0)
            return END;
          if ((v + 3 * u).hi() < 0 && r.hi() <= -2.25)
            return END;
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
#ifdef PC3461_MIDDLE_POSITIVE
          {
#else
          if (
#ifdef PC3461_THREE_FLUX
              c.hi() < 0 ||
#endif
              ((b * A).mag() < 2 && (b * b * c * u).mag() < 3)) {
#endif
            I shift = dr / (2 - 6 * G + r * r * .5);
            dg = dg + shift * A;
            da = da + shift * (r * A * .5 + c * u);
            du = du + shift * (r * u - G * v);
            dv = dv + shift * (10 * u - 1.5 * r * v);
            double z =
#ifdef PC3461_MIDDLE_POSITIVE
                max(dg.mag(), max((b * da / 12).mag(),
                                  (b * b * (c * du + dc * u) / 30).mag()));
#else
#ifdef PC3461_THREE_FLUX
                c.hi() < 0 ?
                    max(dg.mag(), max((b * da / 12).mag(),
                                      (b * b * (c * du + dc * u) / 30).mag())) :
#endif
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
        elapsed = (I(elapsed) + h).hi();
        assert(h <= .51);
#ifdef PC3461_MIDDLE_POSITIVE
        gap = (I(gap) + h).hi();
#endif
#ifndef PC3461_THREE_FLUX
        lastR = r.hi();
        lastH = h;
#endif
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};
using ActualTest = Middle;
struct Stats : ActualTest {
  long count[6]{};
  int depth = 0;
  void cover(orderzero::Axis a, int n = 0) {
    int b = test(a);
#ifdef PC3461_THREE_STRIP
    if (b == HIT)
      b = OPEN;
#endif

    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
    if (n >= 48) {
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
    Middle a;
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
