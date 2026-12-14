struct Test {
  bool outer = false, last = false;
  Shear sh{};
  double alpha = 0, beta = 0, dist = 0;
  int prefer = -1;
  void choose(const Box &u) {
    double score = 0;
    dist = u.t;
    int id = 1;
    for (int i = 0; i < 5; i++)
      if (abs(u.a[0][i]) > 2 * abs(u.a[0][id]))
        id = i;
    if (abs(u.a[0][id]) > .0001) {
      alpha = -u.a[1][id] / u.a[0][id];
      beta = -u.a[2][id] / u.a[0][id];
    } else
      alpha = beta = 0;
    for (int j = 0; j < 3; j++) {
      double e = 0;
      for (int i = 0; i < 5; i++)
        e += abs(u.a[j][i]);
      if (e * u.h[j] > score) {
        score = e * u.h[j];
        prefer = j;
      }
    }
  }
  long work = 0, cells = 0, fails = 0, good = 0, excluded = 0, cut = 0,
       germs = 0, used = 0;
  int depth = 0, restarts = 0;

  double step(const Box &u) {
    double d = max(max(abs(u.c[0]), abs(u.c[1]) * .6),
                   max(abs(u.c[3]) * .6, .18 * max(u.c[2], u.c[4])));
    if (outer && d >= 8)
      return d > 1000  ? .000244140625
             : d > 200 ? .0009765625
             : d > 48  ? .00390625
             : d > 16  ? .0078125
                       : .015625;
    if (last || d > 1.75)
      return d > 4     ? .015625
             : d > 2   ? .03125
             : d > 1.5 ? .0625
             : d > 1.0 ? .125
                       : .25;
    return d > 8 ? .03125 : d > 3 ? .0625 : d > 1.3 ? .125 : .25;
  }
  bool solve(Box u, const Pars &c) {
    try {
      while (true) {
        if (++work > 460)
          return false;
        clip(u, c);
        choose(u);
        if (slowCut(u, c, outer) || cone(u, c)) {
          good++;
          return true;
        }
        if (maximum(u.r) > .15 || maximum(u.s) > 1.e16)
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
    prefer = -1;
    dist = 0;
    bool ok = false;
    try {
      germs++;
      Box u = start(j, dir, 16,
                    outer && j.X.hi() > 3              ? .015625
                    : j.X.lo() < .375 || j.X.hi() > 3. ? .0625
                    : j.X.lo() < .5 || j.X.hi() > 2.   ? .125
                                                       : .25,
                    sh);
      ok = solve(u, c);
    } catch (Drop &) {
      cut++;
      ok = true;
    } catch (Bad &) {
    }
    used += work;
    return ok;
  }

  bool cover(Input a, int lev = 0) {
    ++cells;
    depth = max(depth, lev);
    I X = sh.eval(a), t = a.t, m = a.m, z = 3 * m - 1;
    I V = -logarithm(t), g = m * X * root(t),
      l = (2 - 2 * m) / (X * X * X * root(t)),
      j = (2 - 4 * m) * X * X * X / root(t);
    if ((V - 2 * z).hi() < 0 || g.lo() >= 1 ||
        (g / 2 + 3 * (2 * m * (1 - m)) / (16 * X * X)).lo() > 1 ||
        (6 * g + l + j).hi() < 4) {
      ++cut;
      return true;
    }
    if (outer) {
      // At c=+1 and c=-1 the two affine comparisons are polynomial.
      I P = 2 * m * (1 - m) / (X * X),
        D = 2 * m * (1 - m) * (1 - 2 * m) * X / root(t), rt = root(t),
        t3 = t * rt;
      I h = t * t * t;
      if ((2 * (1 - g * t) * (P - g * h) - D * h).hi() < 0 ||
          ((t - g).lo() > 0 && (2 * (t - g) * (P * h - g) - D * t).lo() > 0) ||
          P.lo() > 2) {
        ++cut;
        return true;
      }
      if ((V - 3 * z).lo() > 0 &&
          ((rt - g).hi() < 0 ||
           (2 * (rt - g) * (P * t3 - g) - D * rt).hi() < 0) &&
          (2 * (1 - g * rt) * (P - g * t3) - D * t3).lo() > 0) {
        ++cut;
        return true;
      }
    }
    if (test(a, Pars(m, t), 1))
      return true;
    if (lev > 60 || ++restarts > 90000) {
      if (!fails++)
        printf("FAIL X%.10g±%.3g t%.10g±%.3g m%.10g±%.3g work%ld\n", X.x, X.r,
               t.x, t.r, m.x, m.r, work);
      return false;
    }
    if (!sh.a && !sh.b && X.x > 1.25 && z.x > .10 &&
        dist * std::sqrt(z.x) > 2.4 && abs(alpha) < 24 && abs(beta) < 100 &&
        a.X.r < .02) {
      double w = wide(abs(alpha) * a.t.r + abs(beta) * a.m.r);
      if (w > 0.25 * a.X.r && w < 4 * a.X.r) {
        sh = {alpha, beta, a.t.x, a.m.x};
        while (a.X.r < X.r + w)
          a.X.r *= 2;
        // Skip a unary step by splitting right here.
        prefer = 0;
      }
    }
    Shear keep = sh;
    double scale = .55 + .18 / std::max(.002, abs(X.x - 1));
    double peak = max(X.r, m.r * std::min(5., 1.1 + abs(X.x - 1)));
    I &v = prefer == 0          ? a.X
           : prefer == 1        ? a.t
           : prefer == 2        ? a.m
           : t.r * scale > peak ? a.t
           : peak > X.r         ? a.m
                                : a.X;
    double x = v.x;
    v.r *= .5;
    for (int j : {-1, 1}) {
      v.x = x + j * v.r;
      assert(v.x - x == j * v.r);
      sh = keep;
      if (!cover(a, lev + 1))
        return false;
    }
    sh = keep;
    return true;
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
  if (argc != 4)
    return 2;
  int side = std::atoi(argv[1]);
  if (side < 0 || side > 1)
    return 2;
  int j = std::atoi(argv[2]), n = std::atoi(argv[3]);
  if (n < 85 || n >= 128 ||
      !((j >= (side ? 7 : -5) && j <= 11) ||
        (j >= (side ? 104 : 111) && j <= 123)))
    return 2;
  I m = n == 85 ? I(687.984375 / 2048, .015625 / 2048)
                : I((n + .5) / 256, 1. / 512);
  I v = j >= 100 ? I((j - 100 + .5) / 32., 1. / 64)
                 : I(1 - 3. * std::ldexp(1., j - 15), std::ldexp(1., j - 15));
  Test sol;
  sol.outer = side;
  sol.last = n >= 117;
  for (int i = 7; i < ((j >= 100 && j < 108) ? 64 : 96); i++) {
    sol.restarts = 0;
    sol.sh = {};
    if (!sol.cover({I((i + .5) / 16, 1. / 32), v, m})) {
      sol.report();
      return 1;
    }
  }
  sol.report();
  return 0;
}
