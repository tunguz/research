// One-end angular derivative at order one, both signs.
// See README.md. Only the divided interval arithmetic is used from the
// order-zero proof. Untested trial shots in estimate() choose coordinates.
// PC3461_ONE_NEXT enables the positive right-cap bound in next_cap.md.
// PC3461_ONE_FLUX additionally chooses the end by the central flux.
// PC3461_ONE_TINY refines the first square in the flux sweep.
#if defined(PC3461_ONE_NEXT) && !defined(PC3461_ONE_POSITIVE)
#error "The new cap bound assumes the positive sign"
#endif
#if defined(PC3461_ONE_TINY) && !defined(PC3461_ONE_FLUX)
#error "The small-square exclusion requires the flux orientation"
#endif
#ifdef PC3461_ONE_NEGATIVE
#define PC3461_FACE_SLOPE
#endif
#define PC3461_FIXED_K
#include "../zero_divided.cpp"
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#define main census_entry
#include "../../census.cpp"
#undef main
#pragma clang diagnostic pop
namespace one {
double low = .024, high = .038472;
// No assumption about the correctness of this numerical picture enters the
// proof. Both tilts are clipped and the enlarged z-domain contains every w.
double estimate(double g, double q) {
  double lo = 0, hi = 4;
  for (int i = 0; i < 30; i++) {
    double w = (lo + hi) / 2;
    int n = D::shoot<14>(g, (1 - q) * w, 2 * g * q * (1 - q) * w * w).rank;
    (n <= 1 ? lo : hi) = w;
  }
  return lo;
}
struct Tilt {
  double g0, q0, s, t;
  void select(double g, double q) {
    g0 = g;
    q0 = q;
#ifdef PC3461_ONE_TINY
    assert(g0 == 1. / 256 && q0 == 1. / 256);
    s = t = 0;
    return;
#endif
    double h = 1. / 4096;
    auto near = [](double x) {
      return max(-128., min(128., std::round(x * 2048.) / 2048.));
    };
    s = near((estimate(g + h, q) - estimate(g - h, q)) / (2 * h));
    t = near((estimate(g, q + h) - estimate(g, q - h)) / (2 * h));
  }
};

using namespace orderzero;
using orderzero::Acc;
using orderzero::T;
struct Test : Series, Tilt {
  // The same normalized initial Taylor recurrence as in zero_divided.cpp
  // with affine w-columns, and a larger G guard in the degree-22 branch.
  template <int m> X initialDir(Axis ax, I dg, I dq, I dw, I mid) {
    auto [g, q, w] = ax;
    p.r = {g.r, q.r, w.r, 0};
    p.s = {0, 0, 0, 1};
    T G = make(g.x, dg, 0), Q = make(q.x, dq, 1);
    T W = make(mid, dw, 2), one = make(1, 0);
    W.v[0] = s;
    W.v[1] = this->t;
    W.bounds(p.r, p.s);
    T P = prod(plus(one, -1, Q), W), tmp = mul(2, plus(one, -1, G));
    T A = plus(P, -1, prod(tmp, G)),
      D = plus(prod(W, Q), -1, prod(tmp, plus(P, -1, G)));
    if (!(G.z < (m == 12 ? .51 : 1.01) && A.z < 6 && D.z < 51 && G.yd < 1 &&
          A.yd < 20 && D.yd < 80))
      throw Bad{};
    if (m == 12 && !(A.z < .7 && D.z < 1.8 && A.yd < 1 && D.yd < 1))
      throw Bad{};
    amp = D;
    D = one;
    // Regular series in t=Q/R^2. Divide d,e by the constant initial amplitude.

    constexpr double cut = 32, t = 1. / (cut * cut);
    X c[m + 1]{};
    c[0] = {G, A, D, mul(-10. / 3, D), plus(mul(6, G), -2, one)};
    for (int i = 0; i < m; i++) {
      Acc h[4]{};
      h[0].add(1, c[i][1]);
      h[1].prod(amp, c[i][2]);
      for (int j = 0; j <= i; j++) {
        auto &x = c[j], &y = c[i - j];
        for (int k = 0; k < 4; k++) {
          if (!j && !k)
            continue;
          Acc f;
          f.prod(y[4], x[k]);
          h[k].add(2 * j + k, f);
        }
        h[2].prod(y[0], x[3]);
      }
      for (int k = 0; k < 3; k++)
        c[i + 1][k] = h[k].finish(t / (i + 1), p);
      Acc f;
      f.add(t, h[3]);
      f.add(-10, c[i + 1][2]);
      c[i + 1][3] = f.finish(1. / (i + 4), p);
      c[i + 1][4] = mul(6, c[i + 1][0]);
    }
    X x{};
    double scale[] = {1, 1. / cut, t, -t / cut};
    for (int i = 0; i < 4; i++) {
      Acc h;
      for (int j = 0; j <= m; j++)
        h.add(scale[i], c[j][i]);
      T y = h.finish(1, p);
      double e = abs(scale[i]) * (m == 12 ? 0x1p-34 : 0x1p-32);
      y.r = up(y.r + e);
      y.d = up(y.d + (m == 12 ? 32 : 256) * e);
      y.bounds(p.r, p.s);
      x[i + (i >= 2)] = y;
    }

    x[2] = make(cut, 0);
    int order[5] = {3, 0, 2, 1, 4};
    for (int k = 0; k < 5; k++)
      x[order[k]].v[k + 4] = 1;
    change(x);
    return x;
  }
  long steps = 0;
  bool debug = false;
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

#ifdef PC3461_ONE_POSITIVE
      if ((D - 2 * (1 - g) * (P - g)).lo() >= 0)
        return BOUND;
#endif
#ifdef PC3461_ONE_FLUX
      if ((q - (1 - q) * g * g * g).hi() <= 0)
        return BOUND;
#endif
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
#ifdef PC3461_ONE_FLUX
        I H0 = G * (2 * G * (1 - G) + r * A + c * u) - sq(A);
        if (H0.hi() <= 0)
          return ESCAPE;
#ifdef PC3461_ONE_TINY
        if (G.lo() >= .7421875 && r.lo() > 0 &&
            (12 * G - 4 - sq(r)).lo() >= 0 && A.lo() >= 0)
          return ESCAPE;
#endif
        if (G.lo() >= .875 && r.lo() > 0 && r.hi() <= 3 && A.lo() >= 0)
          return ESCAPE;
        if ((2 * sq(G * H0) - ang).lo() > 0) {
          I U = c * u, V = -c * v, S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((r * H0 - S).lo() > 0 && (G * S + A * H0).lo() > 0)
            return NODE;
        }
#else
        if ((G * (2 * G * (1 - G) + r * A + c * u) - sq(A)).hi() <= 0)
          return ESCAPE;
        // With our choice of end, d0*G_x is nonnegative at the W node.
        // Before it and while normalized u<0 the product decreases.
        if (u.hi() < 0 && v.lo() >= 0 && (c * A).hi() < 0)
          return NODE;
#endif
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
#ifdef PC3461_ONE_NEXT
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
#ifdef PC3461_ONE_NEXT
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
            // The absolute version of the cap tangent test accepts either sign.
            if ((lhs - I(12) * u.mag() * I(z)).lo() > 0 ||
                (lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return HIT;
          }
          return OPEN;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return OPEN;
#ifdef PC3461_ONE_POSITIVE
        double h = (g0 < .0625 ? .34 : .42) /
#else
        double h = .42 /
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
#ifndef PC3461_GATE_TEST
#ifdef PC3461_ONE_NEGATIVE
#include "negative.hpp"
using ActualTest = Negative;
#else
using ActualTest = Test;
#endif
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
           bw = 12 * a.w.r;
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
#ifdef PC3461_ONE_TINY
      for (int k = -1; k < 210; k++) {
        I w = k == -1    ? I(-.5, .5)
              : k == 209 ? I(32.5, 16.5)
              : k < 48   ? I((k + .5) / 32, 1. / 64)
              : k < 208  ? I(1.5 + (k + .5 - 48) / 64, 1. / 128)
                         : I(10, 6);
#else
      for (int k = -1; k < 55; k++) {
        I w = k == -1   ? I(-.5, .5)
              : k == 54 ? I(32.5, 16.5)
              : k < 48  ? I((k + .5) / 32, 1. / 64)
              : k < 53  ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                        : I(10, 6);
#endif
        work.push_back(
            Axis{I((i + .5) / 128, 1. / 256), I((j + .5) / 128, 1. / 256), w});
      }
  std::vector<Stats> stats(work.size());
#ifdef PC3461_ONE_TINY
  for (size_t i = 0; i < work.size(); i += 211) {
#else
  for (size_t i = 0; i < work.size(); i += 56) {
#endif
    Tilt a;
    a.select(work[i].g.x, work[i].q.x);
    assert(abs(a.s) <= 128 && abs(a.t) <= 128);
#ifdef PC3461_ONE_TINY
    for (int j = 0; j < 211; j++)
#else
    for (int j = 0; j < 56; j++)
#endif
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
  assert(0 <= one::low && one::low < one::high && one::high <= .04);
  int jobs = atoi(argv[1]);
  assert(1 <= jobs && jobs <= 16);
  one::run(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), jobs);
}
#else
} // namespace one
#endif
