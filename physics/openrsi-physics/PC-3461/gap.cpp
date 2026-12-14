// Tight enclosure of the affine value and signed derivative.
I affine(I t, I m) {
  I L = 2 - 2 * m, J = 2 - 4 * m;
  double lo = 0, hi = 1;
  for (int sign : {-1, 1}) {
    double left = lo, right = hi;
    for (int i = 0; i < 22; i++) {
      I a = (left + right) * .5, a3 = a * a * a;
      I F = 4 * (1 - m * a) * (L * t - a3) - L * J * a3 / t;
      if ((sign < 0 ? F.lo() : F.hi()) > 0)
        left = a.x;
      else
        right = a.x;
    }
    if (sign < 0)
      lo = left;
    else
      hi = right;
  }
  return I((lo + hi) * .5, up((hi - lo) * .5));
}
I logarithm(I v) {
  int n = 0;
  while (v.lo() < .7 || v.hi() > 1.5) {
    if (++n > 6)
      throw Bad{};
    v = root(v);
  }
  return (1 << n) * logRatio(v);
}
I direction(I X, I t, I m) {
  I k = affine(t, m);
  I g = m * k, v = t * (2 - 2 * m), z = k * k * k;
  I c = logarithm(k / (X * root(t))) / (-logarithm(t));
  return (2 * v - z) / (3 * v + g * (v - z) / (1 - g)) - .5 + c;
}
struct Test {
  int which = 0;
  long work = 0, cells = 0, fails = 0, good = 0, excluded = 0, cut = 0,
       germs = 0, used = 0;
  int depth = 0, restarts = 0;

  double step(const Box &u) {
    double d = max(max(abs(u.c[0]), abs(u.c[1]) * .6),
                   max(abs(u.c[3]) * .6, .18 * max(u.c[2], u.c[4])));
    return d > 8 ? .03125 : d > 3 ? .0625 : d > 1.3 ? .125 : .25;
  }
  bool solve(Box u, const Pars &c) {
    try {
      while (true) {
        if (++work > 105)
          return false;
        clip(u, c);
        if (cone(u, c)) {
          good++;
          return true;
        }
        if (maximum(u.r) > .15 || maximum(u.s) > 1.e4)
          return false;
        u = advance(u, step(u));
      }
    } catch (Drop &) {
      excluded++;
      return true;
    } catch (Bad &) {
      return false;
    }
  }
  bool test(Input j, const Pars &c, int dir) {
    work = 0;
    bool ok = false;
    try {
      germs++;
      double amp = std::max(1.125 / (j.X.x * j.X.x * j.X.x),
                            .25 * j.X.x * j.X.x * j.X.x) /
                   std::sqrt(j.t.x);
      int N = 13;
      Box u = start(j, dir, N,
                    amp > 350  ? .03125
                    : amp > 85 ? .0625
                    : amp > 24 ? .125
                    : amp > 16 ? .25
                    : amp > 7  ? .375
                               : .5);
      ok = solve(u, c);
    } catch (Drop &) {
      cut++;
      ok = true;
    } catch (Bad &) {
    }
    used += work;
    return ok;
  }
  bool cover(Input a, int depth0 = 0) {
    ++cells;
    depth = max(depth0, depth);
    auto [X, t, m] = a;
    Pars c(m, t);

    if ((m * X * root(t)).lo() >= 1) {
      ++cut;
      return true;
    }
    if (X.r <= X.x * .25) {
      I g = m * X * root(t), P = m * c.L0 / (X * X);
      if (g.lo() >= 1 || (2 * g * P * (48 - 24 * g - 9 * P) - c.K).hi() < 0) {
        cut++;
        return true;
      }
      if ((g * P).lo() > 0) {
        I D = c.K / (2 * g * P);
        if ((6 * g + P / g + 2 * D / P - 4).hi() < 0 ||
            (g * .5 + 3 * P / 16 + D / 48).lo() > 1) {
          cut++;
          return true;
        }
        double width = max(X.r, t.r);
        if (width <= .015625) {

          // In mode 2, a successful fixed-c test without a cone hit
          // has already excluded stability on this whole input.
          long n = good;
          if (test(a, c, which == 0 ? 0 : 1) &&
              (which != 2 || n == good || test(a, c, 0)))
            return true;
        }
      }
    }
    if (depth0 >= 55 || min(X.r, t.r) <= 0x1p-31 || ++restarts > 1500000) {
      if (fails++ < 8)
        printf("FAIL X%.15g±%.3g t%.15g±%.3g m%.9g±%.3g steps%ld lev%d\n", X.x,
               X.r, t.x, t.r, m.x, m.r, work, depth0);
      return false;
    }
    bool ok = true;
    I &v = m.r > max(X.r, t.r) * (X.x < 1 ? .65 : .16) ? a.m
           : X.r * (X.x < 1 ? 2. : .32) >= t.r         ? a.X
                                                       : a.t;
    double x = v.x;
    v.r *= .5;
    for (int sign : {-1, 1}) {
      v.x = x + sign * v.r;
      assert(v.x - x == sign * v.r);
      if (!cover(a, depth0 + 1)) {
        ok = false;
        if (fails > 4)
          return false;
      }
    }
    return ok;
  }
  void report() {
    printf("cells %ld depth %d failed %ld good %ld exclusions %ld cut %ld "
           "germs %ld steps %ld\n",
           cells, depth, fails, good, excluded, cut, germs, used);
    fflush(stdout);
  }
};
int main(int argc, char **argv) {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == std::numeric_limits<double>::min());
  std::setvbuf(stdout, nullptr, _IOLBF, 0);
  if (argc != 4)
    return 2;
  int i = std::atoi(argv[1]), j = std::atoi(argv[2]);
  int mode = std::atoi(argv[3]);
  if (j < 32 || j >= 256 || i < 0 || i >= (j < 64 ? 2 : 3) ||
      (j < 64 ? mode != 2 : (mode != 0 && mode != 1)))
    return 2;
  const I region[] = {j < 48   ? I(.8125, .1875)
                      : j < 64 ? I(.71875, .28125)
                               : I(.625, .375),
                      I(2, 1), I(8, 5)};
  Input box{region[i], {(j + .5) / 512, 0x1p-10}, {7. / 16, 0x1p-10}};
  Test test;
  test.which = mode;
  bool ok = test.cover(box);
  test.report();
  return ok ? 0 : 1;
}
