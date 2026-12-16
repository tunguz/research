// First point at G=7/8 in the right inward direction. See neg_low_first.md.
#define PC3461_FIXED_K
#include "../zero_divided.cpp"
using namespace orderzero;

using DropBox = std::array<I, 4>;
struct Run : Series {
  bool debug = false;
  long work = 0;
  long stat[10]{};
  int depth = 0;
  int test(DropBox ax) {
    try {
      auto [r, a, h, t] = ax;
      I g = .875, A = a / g, z = .5 * (r + A) + t;
      if ((r * r).hi() < 6.5 || (r * r).lo() > 8 || h.lo() > .164 ||
          (A + z).hi() < .625 || (r - z).hi() < .75)
        return 1;
      I u = h - .21875 - r * a + sq(a) / g;
      if (u.hi() <= 0)
        return 1;
      I J = .25 * sq(r) + 1.5 * r * A - .75 * sq(A) - sq(t) - 1.25 - h / g;
      if (J.hi() < 0 || (g * h * h * J).lo() > 1. / 8192 || J.lo() > 1.1)
        return 1;
      I v = (2 * (a + r * u) - a * u / g - h * z) / g;
      if (v.hi() <= 0 || (8 * r * v - 47 * u).lo() > 0 ||
          (3 * (sq(r) - 3) * r * v - (10 * sq(r) - 15) * u).hi() < 0)
        return 1;
      this->p.r = {r.r, a.r, h.r, t.r};
      this->p.s = {};
      amp = make(1, 0);
      orderzero::T R = make(r.x, 0, 0), AA = make(a.x, 0, 1),
                   P = make(h.x, 0, 2), inv = make(I(8) / 7, 0),
                   Z = plus(make(t.x, 0, 3), .5, plus(R, 1, prod(inv, AA)));
      orderzero::T U = plus(plus(plus(P, -1, make(.21875, 0)), -1, prod(R, AA)),
                            1, prod(inv, prod(AA, AA)));
      orderzero::T V = prod(inv, plus(plus(mul(2, plus(AA, 1, prod(R, U))), -1,
                                           prod(inv, prod(AA, U))),
                                      -1, prod(P, Z)));
      X x = {make(g, 0), AA, R, U, V};
      for (int i = 0; i < 5; i++)
        x[i].v[i + 4] = 1;
      change(x);
      double lastR = 4, lastH = 0, tau = 0;
      bool first = false;
      for (int m = 0; m < 120; m++) {
        ++work;
        I G(x[0].x, x[0].yr), A(x[1].x, x[1].yr), r(x[2].x, x[2].yr),
            U(x[3].x, x[3].yr), V(-x[4].x, x[4].yr);
        if (debug)
          printf("%d g %.6g+-%g A %.6g+-%g r %.6g+-%g U %.6g+-%g V %.6g+-%g\n",
                 m, G.x, G.r, A.x, A.r, r.x, r.r, U.x, U.r, V.x, V.r);
        if (G.hi() <= 0 || G.lo() >= 1)
          return 2;
        I H = G * (2 * G * (1 - G) + r * A + U) - sq(A);
        if (H.hi() <= 0 || (8 * G * H).lo() > 1)
          return 2;
        tau = min(4.,
                  (I(tau) +
                   I(lastH) * (I(3.2) + I(1.25) * max(3., max(lastR, -r.lo()))))
                      .hi());
        if (!first && tau < 3.14 && V.hi() < 0)
          tau = 0;
        if (V.lo() > 0)
          first = true;
        if ((!first && tau < 3.14) || V.lo() > 0) {
          if (r.hi() <= -3)
            return 3;
          I S = 2 * G * (A + r * U) + G * G * V - A * U;
          if ((G * S + A * H).hi() <= 0)
            return 3;
          if (!first && V.hi() < 0 && U.hi() < 0 && A.hi() < 0 && G.hi() < .82)
            return 4;
        }
        if (V.lo() > 0 && (U.lo() > 0 || A.hi() < 0)) {
          if (G.hi() < .82 || A.lo() >= 0)
            return 4;
          if (r.hi() < 1.88 && (6 * G - 2 - .5 * sq(r)).hi() < 0)
            return 4;
        }
        if (first && V.hi() < 0)
          return 0;
        if (r.r > 1.5 || G.r > .25 || V.r > 8 || U.r > 4)
          return 0;
        double h = .34 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          return 0;
        lastR = r.hi();
        lastH = h;
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return 0;
  }
  void cover(DropBox a, int n = 0) {
    int b = test(a);
    ++stat[b];
    depth = max(depth, n);
    if (b)
      return;
    if (n >= 54) {
      debug = true;
      test(a);
      printf("FAIL");
      for (auto x : a)
        printf(" %.14g %.5g", x.x, x.r);
      puts("");
      fflush(stdout);
      exit(1);
    }
    int d = 0;
    double mx = 0;
    const double weights[4] = {1, 14, 6, .0225 + 6 * a[2].mag()};
    for (int i = 0; i < 4; i++)
      if (a[i].r * weights[i] > mx)
        mx = a[i].r * weights[i], d = i;
    auto &x = a[d];
    double l = x.x - x.r, h = x.x + x.r;
    x.r /= 2;
    x.x -= x.r;
    assert(x.x - x.r == l && (x.x + 2 * x.r) + x.r == h && x.r >= 0x1p-49);
    cover(a, n + 1);
    x.x += 2 * x.r;
    cover(a, n + 1);
  }
};
int main(int argc, char **argv) {
  checkEnvironment();
  Run s;
  assert(argc == 5);
  for (int i = atoi(argv[1]); i < atoi(argv[2]); i++)
    for (int j = atoi(argv[3]); j < atoi(argv[4]); j++) {
      s.cover({I((i + .5) / 16, 1. / 32), I(-(j + .5) / 64, 1. / 128),
               I(.09375, .09375), I(0, .875)});
      printf("PASS %d %d %d %ld %ld %ld %ld %ld %ld\n", i, j, s.depth,
             s.stat[0], s.stat[1], s.stat[2], s.stat[3], s.stat[4], s.work);
      fflush(stdout);
    }
}
