struct Test {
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
  long work = 0, cells = 0, good = 0, excluded = 0, cut = 0, germs = 0,
       used = 0;
  int depth = 0, restarts = 0;

  double step(const Box &u) {
    double d = max(max(abs(u.c[0]), abs(u.c[1]) * .6),
                   max(abs(u.c[3]) * .6, .18 * max(u.c[2], u.c[4])));
    return d > 4     ? .015625
           : d > 2   ? .03125
           : d > 1.5 ? .0625
           : d > 1.0 ? .125
                     : .25;
  }
  bool solve(Box u, const Pars &c) {
    try {
      while (true) {
        if (++work > 500)
          return false;
        clip(u, c);
        choose(u);
        if (cone(u, c)) {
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
  bool test(Input j, const Pars &c, I t) {
    work = 0;
    prefer = -1;
    dist = 0;
    bool ok = false;
    try {
      germs++;
      Box u = start(j, t, 16, j.J.x > 8 ? .125 : .25, sh);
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
    auto [G, L, J] = a;
    G = sh.eval(a);
    if (G.hi() < .625 || G.lo() > 1) {
      ++cut;
      return true;
    }
    prefer = -1;
    dist = 0;
    I P = G * L, K = G * P * P * J;
    if ((6 * G + L + J).hi() < 4 || K.lo() > .01 || P.lo() > .0390625 ||
        P.hi() < .001953125) {
      ++cut;
      return true;
    }
    auto bisect = [&](bool lower) {
      double l = .46875, r = .5;
      for (int i = 0; i < 16; i++) {
        double y = (l + r) * .5;
        I x = y;
        I f = 8 * x * x * x * sq(1 - x) * (1 - 2 * x);
        if (lower ? f.lo() > K.hi() : f.hi() > K.lo())
          l = y;
        else
          r = y;
      }
      return lower ? l : r;
    };
    I l = bisect(true), r = bisect(false);
    I m = (l + r) * .5 + I(0, 1) * (r - l) * .5;
    I A = 2 * m * m * m * (1 - m), t = G * G * P / A;
    if (t.lo() > .25 ||
        (t.lo() > .125 && (16 * P - 2 * m * (1 - m)).lo() > 0)) {
      ++cut;
      return true;
    }
    if (t.lo() > 0) {
      I alpha = root(t);
      if ((2 * (1 - G * alpha) * (A - G * G * G * alpha) -
           J * P * .5 * G * G * alpha)
              .lo() > 0) {
        ++cut;
        return true;
      }
      if (test(a, Pars(m, t), t))
        return true;
    }
    if (lev > 54 || ++restarts > 400000) {
      printf("FAIL G%.9g+%.2g L%.9g+%.2g J%.9g+%.2g K%.6g t%.6g depth%d "
             "nodes%ld work%ld\n",
             G.x, G.r, L.x, L.r, J.x, J.r, K.x, t.x, depth, cells, used);
      return false;
    }
    if (dist < 4.)
      prefer = -1;
    if (!sh.a && !sh.b && dist > 5.5 && abs(alpha) < 200 && abs(beta) < 1 &&
        a.G.r < .00390625) {
      double w = wide(abs(alpha) * a.L.r + abs(beta) * a.J.r);
      if (w > 0.25 * a.G.r && w < 3.8 * a.G.r) {
        sh = {alpha, beta, L.x, J.x};
        while (a.G.r < G.r + w)
          a.G.r *= 2;
        prefer = 0;
      }
    }
    Shear keep = sh;
    double x = a.G.r * 6, y = L.r / L.x, z = J.r / (J.x + 1);
    I &v = prefer == 0      ? a.G
           : prefer == 1    ? a.L
           : prefer == 2    ? a.J
           : x >= max(y, z) ? a.G
           : y >= z         ? a.L
                            : a.J;
    double w = v.x;
    v.r *= .5;
    for (int k : {-1, 1}) {
      v.x = w + k * v.r;
      assert(v.x - w == k * v.r);
      sh = keep;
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
  if (argc != 4)
    return 2;
  int n = atoi(argv[1]), i = atoi(argv[2]), j = atoi(argv[3]);
  if (n < 10 || n > 15 || i < -9 || i > -5 || j < 0 || j >= 6)
    return 2;
  Test u;
  double d = std::ldexp(1., i);
  if (!u.cover(
          {I((n + .5) / 16, 1. / 32), I(d * 1.5, d * .5), I((j + .5) * 4, 2)}))
    return 1;
  printf("PASS %d %d %d %ld %ld %ld %ld %ld %ld %d\n", n, i, j, u.cells,
         u.germs, u.used, u.good, u.excluded, u.cut, u.depth);
}
