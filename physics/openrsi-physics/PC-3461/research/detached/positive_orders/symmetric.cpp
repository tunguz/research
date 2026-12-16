// Reflection-fixed odd orders. Start exactly at the middle mode zero.
#define PC3461_FIXED_K
#include "../zero_divided.cpp"
namespace symmetric {
using namespace orderzero;
using orderzero::T;
constexpr double bounds[] = {.038472, .042765, .0435243265, .0437393789,
                             .043818766};
int countOrders = 1;
struct Test : Series {
  long steps = 0;
  bool debug = false;
  int test(Axis ax, int n) {
    try {
      I m = ax.g, l = ax.q;
      I J = 4 - 6 * m - l;
      double minK = (m * m * m * l * l * J).lo();
      if (J.hi() <= 0 || minK > bounds[countOrders - 1])
        return BOUND;
      p.r = {m.r, l.r, 0, 0};
      p.s = {0, 0, 0, 1};
      T M = make(m.x, m * (2 * J - l) / 16, 0);
      T L = make(l.x, -l * (3 * J - 6 * m) / 16, 1);
      amp = prod(M, plus(plus(L, -2, make(1, 0)), 2, M));
      X x{M, make(0, 0), make(0, 0), make(1, 0), make(0, 0)};
      for (int i = 0; i < 5; i++)
        x[i].v[4 + i] = 1;
      change(x);
      I c(amp.x, amp.yr), dc(amp.v[3], amp.d);
      int sign = 1, lower = 0, upper = 0;
      I delta(0);
      for (int k = 0; k < 512; k++) {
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
        if ((G * (2 * G * (1 - G) + r * A + c * u) - sq(A)).hi() <= 0)
          return ESCAPE;
        // Definite signs and the lower bound on zero spacing give both
        // lower and upper bounds for the number of half-interval nodes.
        int hit = v.lo() > 0 ? 1 : v.hi() < 0 ? -1 : 0;
        if (hit) {
          int diff = sign != hit;
          lower += diff;
          if (lower >= countOrders)
            return NODE;
          int possible = 1 + int((delta * 1.25).hi());
          upper += possible - ((possible - diff) % 2);
          sign = hit;
          delta = I(0);
        }
        auto noOrder = [&]() {
          for (int i = lower; i < countOrders; i++) {
            if (minK > bounds[i])
              continue;
            int last = (i % 2 == 0) ? 1 : -1;
            if ((last * u).lo() >= 0 || (last * v).hi() <= 0)
              continue;
            int diff = sign != last;
            int possible = 1 + int((delta * 1.25).hi());
            if (i >= lower + diff &&
                i <= upper + possible - ((possible - diff) % 2))
              return false;
          }
          return true;
        };
        if (r.hi() <= -3) {
          I val = -r * v - I(-4, 2) * u;
          if (val.lo() > 0 || val.hi() < 0 || noOrder())
            return END;
        }
        if (r.hi() <= -4) {
          I b = -r, H(-3.5, .5);
          I val = b * v - H * u;
          if (val.lo() > 0 || val.hi() < 0 || noOrder())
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
            // Any match also satisfies h=bv/u. Use it when sharper.
            if (countOrders >= 5 && (u.lo() > 0 || u.hi() < 0)) {
              I H2 = b * v / u;
              if (H2.r < H.r)
                H = H2;
            }
            double factor = 12;
            if (countOrders >= 5 && G.hi() < .375 && (b * A).mag() < .05 &&
                (b * b * c * u).mag() < .10) {
              factor = 2;
              // Enclose h at the cut via its Volterra equation and bound
              // the whole remaining segment at each intermediate pass.
              I t = 1 / (b * b), T = I(.5, .5) * t;
              I R = G + I(0, .0066);
              I C = 6 * R - 2, Hfull(-3.5, .5);
              for (int k = 0; k < 4; k++) {
                I f = -((5 * Hfull + 20) * C + R * Hfull * Hfull) /
                      (4 * (1 - 2 * C * T));
                Hfull = -I(10) / 3 + T * f;
                H = -I(10) / 3 + t * f;
              }
              I rem = b * v - H * u;
              if (rem.lo() > 0 || rem.hi() < 0)
                return END;
            }
            I lhs = b * dv - H * du;
            if (debug)
              printf("tangent %.5g +-%g rhs %.5g\n", lhs.x, lhs.r,
                     factor * u.mag() * z);
            // The absolute version of the cap tangent test accepts either sign.
            if ((lhs - I(factor) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(factor) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h = (countOrders >= 5 && n >= 28 ? .24 : .42) /
                   (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        x = step(x, h);
        delta = delta + I(h);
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
    int b = test(a, n);

    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
    if (n >= 74) {
      printf("FAILED g%.16g q%.16g w%.16g\n", a.g.x, a.q.x, a.w.x);
      debug = true;
      test(a, n);
      std::exit(1);
    }
    I &x = a.q.r >= 4 * a.g.r ? a.q : a.g;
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

void run(int jobs) {
  std::vector<Axis> work;
  for (int i = 0; i < 86; i++)
    for (int j = 0; j < 128; j++) {
      int N = (countOrders >= 5 && i >= 40 && i <= 43 && j >= 40 && j <= 46)
                  ? 32
                  : 1;
      for (int a = 0; a < N; a++)
        for (int b = 0; b < N; b++)
          work.push_back(Axis{I((i + (a + .5) / N) / 128, 1. / (256 * N)),
                              I((j + (b + .5) / N) / 32, 1. / (64 * N)), 0});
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
    total.depth = max(z.depth, total.depth);
  }
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == long(work.size()) + c[0]);
  printf("PASS %zu %ld %ld %ld %ld %ld %ld %d %ld\n", work.size(), c[0], c[1],
         c[2], c[3], c[4], c[5], total.depth, total.steps);
}
} // namespace symmetric
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 3);
  symmetric::countOrders = atoi(argv[2]);
  assert(symmetric::countOrders >= 1 && symmetric::countOrders <= 5);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  symmetric::run(jobs);
}
