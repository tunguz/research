// Initial jets of every match of order at least four, in flux orientation.
// See four_exhaust.md.
#include <fstream>
#include <string>
#define PC3461_THREE_RISE
#define PC3461_THREE_CROSS
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"

namespace one {
constexpr double lengthFactor = .41, wWeight = 12;
constexpr int limit = 30;
struct Locate : Test {
  // Trial shots affect only tilts. Every tilt must satisfy the clip.
  double estimate(double g, double q) {
    double lo = 0, hi = 4;
    for (int i = 0; i < 30; i++) {
      double w = (lo + hi) / 2;
      int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
      (n <= 4 ? lo : hi) = w;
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

  int test(Axis ax, bool candidates = false) {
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
      if ((q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;

      I ratio = 2 * q * (1 - q) * sq(w);
      if (high == 1. / 128) {
        if (q.lo() > .125 && q.hi() < .984375 &&
            w.lo() > .6875 && w.hi() < .9375 &&
            ratio.lo() > 3. / 32 && ratio.hi() < .375)
          return HIT;
      } else if (!candidates && g.hi() < .5625 && q.lo() > 1. / 128 && q.hi() < 255. / 256 &&
          w.lo() > .28125 && (w + g).lo() > .625 && (w + g).hi() < 2.125 &&
          ratio.lo() > 1. / 32 && ratio.hi() < .5)
        return HIT;

      if (candidates) {
        // Only run on leaves already retained by the n >= 4 enclosure.
        constexpr double cutoff = 743378625. / 17179869184.;
        if (ang.lo() >= cutoff || ai.lo() >= cutoff ||
            w.hi() <= (.625 * sq(1 - g)).lo() ||
            w.lo() >= (2.5625 * sq(1 - g)).hi())
          return BOUND;
        // The lower-band result is independently checked with --lower.
        if (std::min(ang.hi(), ai.hi()) <= 1. / 128 &&
            ((12 * g).lo() >= 1 || q.hi() <= .125 || q.lo() >= 61. / 64 ||
             w.hi() <= .6875 || w.lo() >= .9375 ||
             ratio.hi() <= 3. / 32 || ratio.lo() >= .375))
          return BOUND;
        I lambda = D - 2 * (1 - g) * (P - g);
        bool pos = lambda.hi() > 0 && P.lo() < .5 && w.lo() < 1.5625 &&
                   (g.hi() >= .125 || (9 * P).lo() < 4);
        bool neg = lambda.lo() < 0 && g.lo() < .5 && D.lo() < .53125;
        if (!pos && !neg)
          return BOUND;
      }
      X x;
      auto init = [&]<int n>() { return initialDir<n>(ax, 0, 0, 0, mid); };
      try {
        x = init.template operator()<12>();
      } catch (Bad &) {
        x = init.template operator()<22>();
      }
      int flips = 0, stage = 0;
      double timeLower = 0;
      double elapsed = 0;
      bool tracked = true;
      I c(amp.x, amp.yr);
      for (int k = 0; k < 200; k++) {
        steps++;
        I s[5];
        for (int j = 0; j < 5; j++)
          s[j] = I(x[j].x, x[j].yr);
        auto [G, A, r, u, v] = s;
        if (G.lo() >= 1 || G.hi() <= 0)
          return ESCAPE;
        I H0 = G * (2 * G * (1 - G) + r * A + c * u) - sq(A);
        if (H0.hi() <= 0 || (8 * G * H0).lo() > 1)
          return ESCAPE;
#include "../order_three/flux.hpp"
        if (candidates) {
          if (timeLower >= 4 && (200 * r).lo() > 401)
            return NODE;
          // At order four there are ten consecutive quadrants, ending -+.
          while (stage < 10) {
            bool uneg = ((stage + 1) / 2) % 2, vneg = (stage / 2) % 2;
            if (!(uneg ? u.lo() > 0 : u.hi() < 0) &&
                !(vneg ? v.lo() > 0 : v.hi() < 0))
              break;
            ++stage;
          }
          if (stage == 10)
            return END;
        }
        // The normal-form potential is at most 15. A gap shorter
        // than .81 can contain at most one mode zero.
        if (elapsed >= .81)
          tracked = false;
        if (tracked && (v.lo() > 0 || v.hi() < 0)) {
          if ((v.hi() < 0) != bool(flips % 2))
            flips++;
          elapsed = 0;
        }
        if (r.hi() <= -1) {
          I b = -r, B = .5 * sq(b) + 2 - 6 * G, xbar = 2 - .25 * sq(b);
          bool cap = b.lo() >= 2.83 || (16 * B - 11 * xbar).lo() >= 0 ||
                     (b.lo() >= 1.125 && (3 * B - 2 * xbar).lo() >= 0) ||
                     (b.lo() >= 2 && (8 * B - 5 * xbar).lo() >= 0);
          if (!cap && B.lo() >= 0) {
            double z = max(
                0., max((9 * G - 1 - sq(b)).hi(), ((5 - 4 * sq(b)) / 7.).hi()));
            if (z <= .5) {
              I d = z * (6 - 2 * I(z));
              if (z == 0 || (1458 * I(max(low, ang.lo())) - sq(d) * d).lo() > 0)
                cap = true;
            }
          }
          if (cap) {
            if (candidates) {
              if (u.lo() >= 0 || v.hi() <= 0 || (b * v + 2 * u).hi() <= 0 ||
                  (b * v + 6 * u).lo() >= 0 ||
                  (tracked && v.lo() > 0 && flips != 4))
                return END;
              stage = 9;
            }
            // No further zeros on the cap, and -b v/u lies in (2,6).
            // The last unfinished sign interval costs at most one zero.
            if ((tracked && flips <= 2) ||
                ((b * v + 2 * u).hi() < 0 && (b * v + 6 * u).hi() < 0) ||
                ((b * v + 2 * u).lo() > 0 && (b * v + 6 * u).lo() > 0))
              return END;
          }
          if (r.hi() <= -4)
            return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
        double h =
            lengthFactor / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        if (candidates)
          timeLower = (I(timeLower) + h).lo();
        elapsed = (I(elapsed) + h).hi();
        assert(h <= .51);
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }
};

// The g,q,z centers and radii have at most 8+30 binary places.
// The tilts have at most 11. Integer output preserves the exact mesh.
using Cell = std::array<long, 9>;
long exact(double x, int bits) {
  double y = std::ldexp(x, bits);
  assert(abs(y) < 0x1p53 && double(long(y)) == y);
  return long(y);
}
struct Stats : Locate {
  long volume49 = 0;
  bool exportCells = false, filter = false;
  long pass[5]{};
  std::vector<Cell> cells;
  long count[7]{};
  int depth = 0;
  void cover(Axis a, int n = 0) {
    int b = test(a);
    if (b == OPEN && n >= limit)
      b = 6;
    if (b == HIT && filter) {
      int c = test(a, true);
      assert(c >= 0 && c < 5);
      pass[c]++;
      if (c != OPEN)
        b = c;
    }
    if (b == HIT) {
      volume49 += exact(8 * a.g.r * a.q.r * a.w.r, 49);
      if (exportCells)
        cells.push_back({128 * long(128 * g0) + long(128 * q0), exact(s, 11),
                         exact(t, 11), exact(a.g.x, 38), exact(a.g.r, 38),
                         exact(a.q.x, 38), exact(a.q.r, 38), exact(a.w.x, 38),
                         exact(a.w.r, 38)});
    }
    count[b]++;
    depth = max(depth, n);
    if (b != OPEN)
      return;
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

void run(int jobs, const char *path, bool filter) {
  const int squares = (high == 1. / 128 ? 32 : 96) * 128, roots = 56 * squares;
  std::vector<Tilt> tilts(squares);
  std::vector<Stats> stats(jobs);
  for (auto &z : stats) {
    z.exportCells = path != nullptr;
    z.filter = filter;
  }
  auto visit = [&](int size, auto body) {
    std::atomic_int index{0};
    std::vector<std::thread> pool;
    for (int t = 0; t < jobs; t++)
      pool.emplace_back([&, t] {
        checkEnvironment();
        for (;;) {
          auto j = index++;
          if (j >= size)
            return;
          body(t, j);
        }
      });
    for (auto &t : pool)
      t.join();
  };
  visit(squares, [&](int, int m) {
    Locate a;
    a.select((m / 128 + .5) / 128, (m % 128 + .5) / 128);
    assert(abs(a.s) <= 128 && abs(a.t) <= 128);
    tilts[m] = a;
  });
  visit(roots, [&](int thread, int index) {
    int m = index / 56, k = index % 56 - 1;
    Stats &a = stats[thread];
    static_cast<Tilt &>(a) = tilts[m];
    I w = k == -1   ? I(-.5, .5)
          : k == 54 ? I(32.5, 16.5)
          : k < 48  ? I((k + .5) / 32, 1. / 64)
          : k < 53  ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                    : I(10, 6);
    a.cover(Axis{I(a.g0, 1. / 256), I(a.q0, 1. / 256), w});
  });
  Stats total;
  for (auto &z : stats) {
    for (int j = 0; j < 7; j++)
      total.count[j] += z.count[j];
    for (int j = 0; j < 5; j++)
      total.pass[j] += z.pass[j];
    total.steps += z.steps;
    total.volume49 += z.volume49;
    if (path)
      total.cells.insert(total.cells.end(), z.cells.begin(), z.cells.end());
    total.depth = max(z.depth, total.depth);
  }
  auto c = total.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] + c[6] == roots + c[0]);
  printf("roots %d splits %ld depth %d states %ld\n", roots, c[0], total.depth,
         total.steps);
  printf(
      "initial %ld escape %ld flux %ld cap %ld retained %ld unresolved %ld\n",
      c[1], c[2], c[3], c[4], c[5], c[6]);
  if (filter) {
    auto p = total.pass;
    assert(p[0] == c[5]);
    printf("order four: retained %ld initial %ld escape %ld flux %ld cap %ld\n",
           p[0], p[1], p[2], p[3], p[4]);
  }
  if (c[6])
    throw std::runtime_error("incomplete cover");
  printf("retained volume %ld/2^49\n", total.volume49);
  if (path) {
    assert(long(total.cells.size()) == c[5]);
    std::sort(total.cells.begin(), total.cells.end());
    std::ofstream out;
    out.exceptions(std::ios::failbit | std::ios::badbit);
    out.open(path);
    out << "square alpha11 beta11 g38 rg38 q38 rq38 z38 rz38\n";
    for (auto &row : total.cells)
      for (size_t j = 0; j < row.size(); j++)
        out << row[j] << (j + 1 == row.size() ? '\n' : ' ');
    out.close();
  }
  puts("PASS");
}
} // namespace one
int main(int argc, char **argv) {
  checkEnvironment();
  assert(argc == 3 || argc == 4);
  const std::string mode(argv[2]);
  assert(mode == "base" || mode == "four" || mode == "lower");
  one::low = 0;
  one::high = mode == "lower" ? 1. / 128 : 45. / 1024;
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 32);
  one::run(jobs, argc == 4 ? argv[3] : nullptr, mode == "four");
}
