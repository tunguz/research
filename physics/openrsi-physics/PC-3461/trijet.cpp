bool reject(const Box &u, I A) {
  Aff q(u, 0), r(u, 1), g(u, 2), f(u, 3), y(u, 4), s(u, 5);
  auto v = g * (2 * g * g * (1 - g) + q * g * y + r * g * f - q * f * f);
  if ((v - A).range().lo() > 0 || v.range().hi() < 0)
    return true;
  auto v1 = (4 - 2 * g) * g * g * f + 2 * r * g * g * y + g * g * g * s +
            r * g * f * f - q * f * f * f;
  return v1.range().hi() < 0;
}

struct Cover {
  long count = 0, steps = 0, germs = 0;
  int depth = 0;
  bool upper = false, small = false;
  long cuts = 0, drops = 0, charts = 0;
  bool test(Input a, I A) {
    auto [P, D, g] = a;
    try {
      double cut = upper                               ? .125
                   : D.x > 3 && g.x > .45              ? .0625
                   : D.x > 1 || P.x > 2.5 || g.x > .45 ? .125
                                                       : .25;
      ++germs;
      Box u = start(a, 0, 16, cut);
      u.dmode = true;
      for (int k = 0; k < 48; k++) {
        ++steps;
        auto [q, r, g, f, y, s] = u.state();
        if (g.lo() > 1 || g.hi() < 0 || q.hi() < 0)
          return true;
        if (q.lo() < 0 || g.lo() < 0 || g.r > .2)
          return false;
        if (reject(u, A))
          return true;
        double d =
            max(max(abs(u.c[0]), abs(u.c[1])), max(abs(u.c[3]), abs(u.c[2])));
        double h = d > 100                      ? .015625
                   : d > 32                     ? .03125
                   : d > 3                      ? .0625
                   : d > 1.3 || abs(u.c[4]) > 1 ? .125
                                                : .375;
        u = enclose(u, advance(u, h));
      }
    } catch (Bad &) {
    }
    return false;
  }
  I angular(I K) {
    auto bisect = [&](bool lower) {
      double l = .328125, r = .5;
      for (int i = 0; i < 25; i++) {
        double y = (l + r) * .5;
        I x = y;
        I f = 8 * x * x * x * sq(1 - x) * (1 - 2 * x);
        if (y <= 1. / 3 || (lower ? f.lo() > K.hi() : f.hi() > K.lo()))
          l = y;
        else
          r = y;
      }
      return lower ? l : r;
    };
    I l = bisect(true), r = bisect(false);
    I a = 2 * l * l * l * (1 - l), b = 2 * r * r * r * (1 - r);
    return (a + b) * .5 + I(0, 1) * (b - a) * .5;
  }
  bool cover(Input a, int lev = 0) {
    ++count;
    depth = max(depth, lev);
    auto [P, D, g] = a;
    I B = g * g * P, K = 2 * g * P * D;
    double limit = upper || small ? 1. : (P.lo() > .03125 ? .125 : .25);
    if ((g / 2 + 3 * P / 16 + D / 48).lo() > 1 || B.lo() > .125 * limit ||
        K.lo() > .043896) {
      ++cuts;
      return true;
    }
    I A = upper ? I(.125) : angular(K);
    I t = B / A;
    if (small) {
      if (P.lo() > .03125 || (5 * t).hi() < 1) {
        ++cuts;
        return true;
      }
    } else if (!upper) {
      if (t.lo() > limit) {
        ++cuts;
        return true;
      }
      // Use the largest possible t for each sign.
      double v = min(t.hi(), limit);
      I alpha = root(I(v));
      bool negativeExcluded =
          (2 * (1 - g * alpha) * (A - g * g * g * alpha) - D * g * g * alpha)
              .lo() > 0;
      if (P.lo() > 2) {
        v = min(v, .0625);
        alpha = root(I(v));
      }
      bool positiveExcluded =
          t.lo() > v || (P * P * P * v * v - A).hi() < 0 ||
          g.lo() > alpha.hi() ||
          (2 * (alpha - g) * (P * alpha * alpha * alpha - g) - D * alpha).hi() <
              0;
      if (positiveExcluded && negativeExcluded) {
        ++cuts;
        return true;
      }
      if (g.lo() > .625 && P.lo() > .001953125 && P.hi() < .0390625 &&
          (D - 12 * P).hi() < 0 && K.hi() < .01) {
        ++charts;
        return true;
      }
    }
    if (P.r <= .25 && g.r <= .125 && D.r <= 4 && test(a, A)) {
      ++drops;
      return true;
    }
    if (lev > 56 || count > 500000) {
      printf("FAIL g%.9g+%.2g P%.9g+%.2g D%.9g+%.2g K%.6g t%.6g depth%d "
             "nodes%ld\n",
             g.x, g.r, P.x, P.r, D.x, D.r, K.x, t.x, depth, count);
      return false;
    }
    double wr = !upper && g.x > .45 ? .05 : .15;
    I &z = g.r >= max(.5 * P.r, wr * D.r) ? a.m
           : P.r >= 2 * wr * D.r          ? a.X
                                          : a.t;
    double x = z.x;
    z.r *= .5;
    for (int k : {-1, 1}) {
      z.x = x + k * z.r;
      assert(z.x - x == k * z.r);
      if (!cover(a, lev + 1))
        return false;
    }
    return true;
  }
};

int main(int argc, char **argv) {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double subnormal = std::numeric_limits<double>::min() / 2;
  assert(subnormal > 0 &&
         subnormal + subnormal == std::numeric_limits<double>::min());
  if (argc != 3)
    return 2;
  int side = atoi(argv[1]), n = atoi(argv[2]);
  if (side < 0 || side > 2 || n < 0 || n > 15)
    return 2;
  Cover u;
  u.upper = side == 0;
  u.small = side == 2;
  I P = u.upper ? I(4.375, 1.625) : I(4., 4.);
  if (!u.cover({P, I(32., 32.), I((n + .5) / 16, 1. / 32)}))
    return 1;
  printf("PASS %d %d %ld %ld %ld %ld %ld %ld %d\n", side, n, u.count, u.germs,
         u.steps, u.charts, u.drops, u.cuts, u.depth);
}
