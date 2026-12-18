// Order zero with prescribed endpoint slopes. See zero_strip.md.
#define PC3461_SLOPE_STRIP
#include "zero_faces.cpp"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#define main census_entry
#include "../census.cpp"
#undef main
#pragma clang diagnostic pop
namespace strip {
using namespace face;
using namespace orderzero;
// Integer bounds on beta^2, inclusive. The decimal angular cap is
// deliberately slightly larger than the exact fractional cutoff.
struct Bounds {
  double cap;
  int lower, lowerDen, upper, upperDen;
};
constexpr Bounds panels[] = {{.013885, 4, 25, 25, 9},
                             {.006943, 49, 625, 4, 25},
                             {.02083, 16, 25, 25, 16}};
Bounds range0;
// The trial shots only suggest the tilt. Arbitrary bounded choices work.
double estimate(double g, double q) {
  double lo = 0, hi = 4;
  for (int i = 0; i < 30; i++) {
    double w = (lo + hi) / 2;
    int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
    (n <= 0 ? lo : hi) = w;
  }
  return lo;
}
struct Tilt {
  double g0, q0, s, t;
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
};

bool freeSlope(Col x, Col y, I u, I t, bool debug) {
  I cost = I(3) * u.mag();
  I margin = (y.N.x < 0 ? -y.N : y.N) - cost * y.z();
  if (margin.lo() <= 0)
    return false;
  double k = -x.N.x / y.N.x;
  Col c = x.plus(k, y);
  double rad = ((c.N.mag() + cost * c.z()) / margin).mag();
  Col z = c.plus(I(0, rad), y);
  I T(t.hi()), H = 1 - 8 * T;
  I rate = (8 / H + 54 * T / sq(H));
  I errG = (powerExp(30 * T) - 1 - 30 * T) * rate / 900;
  I error = 6 * errG * z.z() / sq(H);
  z.ell = z.ell - 6 * t * z.g / (1 + I(-2, 6) * t);
  if (debug)
    printf(" m %.3g k %.5g +-%.4g log %.5g +-%.3g error %.4g\n", margin.lo(), k,
           rad, z.ell.x, z.ell.r, error.mag());
  return abs(z.ell.x) > up(z.ell.r + error.mag());
}
struct Test : Tilt {
  long steps = 0;
  bool debug = false;
  int test(Axis ax) {
    auto [cap, lo, dl, hi, dh] = range0;
    try {
      auto [g, q, w] = ax;
      I shift = s * (I(g.x) - g0) + t * (I(q.x) - q0);
      w = w + s * (g - g0) + t * (q - q0);
      I P = (1 - q) * w, D = q * w;
      if (w.hi() <= 0 || w.lo() >= 16 ||
          (2 * g * q * (1 - q) * w * w).lo() > cap ||
          (8 * g * g * P).lo() > 1 || (g / 2 + 3 * P / 16 + D / 48).lo() > 1 ||
          (D - 2 * (1 - g) * (P - g)).lo() > 0 || (P - g).hi() <= 0)
        return BOUND;
      Path a, b;
      I aa = g / 16, bb = q * (1 - q) / 16;
      // A shear of the fixed-K tangent basis. The second column can
      // wait until the first path reaches a viable return section.
      double x0 = g.x * s + w.x * .5,
             y0 = q.x * (1 - q.x) * t + w.x * (1 - 2 * q.x) * .5;
      bool swap = abs(x0) > abs(y0);
      double k =
          (swap ? x0 : y0) == 0 ? 0 : -(swap ? y0 : x0) / (swap ? x0 : y0);
      a.x = a.initialDir<22>(
          ax, aa * (swap ? k : 1), bb * (swap ? 1 : k),
          -w * ((swap ? k : 1) + (swap ? 1 : k) * (1 - 2 * q)) / 32, shift, s,
          t);
      double hs[201];
      int done = -1;
      for (int i = 0; i < 200; i++) {
        steps++;
        a.get();
        auto [G, A, r, u, v] = a.s;
        I B = -r, c(a.amp.x, a.amp.yr);
        if (debug)
          printf("i %d g %.8g w %.9g r %.7g +-%g G %.4g A %.4g u %.4g v %.4g l "
                 "%.4g+-%g\n",
                 i, g.x, w.x, r.x, r.r, G.x, A.x, u.x, v.x, a.lg.x, a.lg.r);
        if (G.lo() >= 1 || G.hi() <= 0)
          return ESCAPE;
        if (G.lo() > .996 && r.lo() > 2.78 && r.hi() < 2.8284 && A.lo() > 0)
          return ESCAPE;
        if (v.hi() <= 0)
          return NODE;
        I U = c * u;
        if ((G * (2 * G * (1 - G) + r * A + U) - A * A).hi() < 0)
          return ESCAPE;
        if (B.lo() > 0 && A.lo() > 0 && U.lo() > 0 && G.lo() > .3334) {
          I H = B * B + 4 - 12 * G;
          if (H.hi() <= 0 ||
              (I(H.hi()) * powerExp(2 * a.lg) * dl).hi() < 1024 * lo)
            return BOUND;
        }
        if (B.lo() >= 3) {
          I val = B * v - I(-4, 2) * u;
          if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0)
            return END;
          I Q0 = powerExp(2 * a.lg) / 1024;
          if (((B * B + 4) * Q0 * dl).hi() < lo ||
              ((B * B - 8) * Q0 * dh).lo() > hi)
            return BOUND;
        }
        if (B.lo() >= 4) {
          I val = B * v - I(-3.5, .5) * u;
          if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0)
            return END;
          if ((B * A).mag() < 2 && (B * B * U).mag() < 3) {
            I T = I(1) / sq(B);
            I range = G + I(0, (9 * T).mag());
            I beta2 = (B * B + 4 - 12 * range) * powerExp(2 * a.lg) / 1024;
            if ((beta2 * dl).hi() < lo || (beta2 * dh).lo() > hi)
              return BOUND;
            if (B.lo() >= 5 && T.hi() < .04 && u.hi() < 0) {
              if (done < 0) {
                b.x = b.initialDir<22>(ax, swap ? aa : I(0), swap ? I(0) : bb,
                                       swap ? -w / 32 : -w * (1 - 2 * q) / 32,
                                       shift, s, t);
                done = 0;
              }
              while (done < i) {
                b.x = b.step(b.x, hs[done++]);
                steps++;
              }
              b.get();
              auto x = a.column(0), y = b.column(0);
              if (freeSlope(x, y, u, T, debug) || freeSlope(y, x, u, T, debug))
                return HIT;
            }
          }
          if (B.lo() >= 11)
            return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h = .42 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        hs[i] = h;
        a.x = a.step(a.x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};
struct Stats : Test {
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
           bw = 24 * a.w.r;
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
              : k == 54 ? I(16.5, .5)
              : k < 48  ? I((k + .5) / 32, 1. / 64)
              : k < 53  ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                        : I(10, 6);
        work.push_back(
            Axis{I((i + .5) / 128, 1. / 256), I((j + .5) / 128, 1. / 256), w});
      }
  std::vector<Stats> stats(work.size());
  for (size_t i = 0; i < work.size(); i += 56) {
    Tilt a;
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

} // namespace strip
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 7);
  int panel = atoi(argv[6]);
  assert(panel >= 0 && panel < 3);
  strip::range0 = strip::panels[panel];
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  strip::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
