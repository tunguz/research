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
      Box u = start(j, t, 18, .125, sh);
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

    I P = sh.eval(a), G = a.L, D = a.J, L = a.L, J = a.J;
    I K = 2 * G * P * D;
    if (G.hi() <= 0 || P.hi() < .11 || P.lo() > 2.75 || K.lo() > .043896 ||
        (G * G * P).lo() > .0078125 || (G * G * P).hi() < .00077) {
      ++cut;
      return true;
    }
    prefer = -1;
    dist = 0;
    auto bisect = [&](bool lower) {
      double l = .3359375, r = .5;
      for (int i = 0; i < 16; i++) {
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
    I m = (l + r) * .5 + I(0, 1) * (r - l) * .5;
    I a0 = 2 * l * l * l * (1 - l), a1 = 2 * r * r * r * (1 - r);
    I A = (a0 + a1) * .5 + I(0, 1) * (a1 - a0) * .5, t = G * G * P / A;

    if (t.lo() > .0625 || t.hi() < .015625 ||
        (4 * P - 2 * m * (1 - m)).hi() < 0) {
      ++cut;
      return true;
    }
    if (t.lo() > .003 && P.lo() > .05 && G.lo() > 0) {
      I V = -logarithm(t), z = 3 * m - 1;
      I r4 = root(root(t)), r = r4 * root(r4);
      I rt = root(t);
      if ((V - 5 * z).hi() < 0 ||
          (2 * (1 - G * rt) * (P - G * t * rt) - D * t * rt).hi() < 0 ||
          ((rt - G).lo() > 0 &&
           (2 * (rt - G) * (P * t * rt - G) - D * rt).lo() > 0) ||
          ((V - 6 * z).lo() > 0 &&
           ((r - G).hi() < 0 ||
            (2 * (r - G) * (P * r * r * r - G) - D * r).hi() < 0))) {
        ++cut;
        return true;
      }
      if (test(a, Pars(m, t), t))
        return true;
    }
    if (lev > 54 || ++restarts > 27000) {
      printf("FAIL P%.9g+%.2g g%.9g+%.2g D%.9g+%.2g K%.6g t%.6g depth%d "
             "nodes%ld work%ld\n",
             P.x, P.r, G.x, G.r, D.x, D.r, K.x, t.x, depth, cells, used);
      return false;
    }
    if (dist < 1.)
      prefer = -1;
    if (!sh.a && !sh.b && dist > 2. && abs(alpha) < 100 && abs(beta) < 50 &&
        a.G.r < .03125) {
      double w = wide(abs(alpha) * a.L.r + abs(beta) * a.J.r);
      if (w > 0.25 * a.G.r && w < 3.8 * a.G.r) {
        sh = {alpha, beta, L.x, J.x};
        I need = I(a.G.r) + I(abs(sh.a)) * a.L.r + I(abs(sh.b)) * a.J.r;
        while (a.G.r < P.r + w)
          a.G.r *= 2;
        assert(sh.l == a.L.x && sh.j == a.J.x && a.G.r >= need.hi());
        prefer = 0;
      }
    }
    Shear keep = sh;
    double x = a.G.r, y = L.r * 8, z = J.r * 4;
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
  if (n < 0 || n > 21 || i < 0 || i > 15 || j < 0 || j >= 24)
    return 2;
  Test u;
  double d = 1. / 64;
  if (!u.cover({I((n + .5) / 8, 1. / 16), I(d * (i + .5), d * .5),
                I((j + .5) / 8, 1. / 16)}))
    return 1;
  printf("PASS %d %d %d %ld %ld %ld %ld %ld %ld %d\n", n, i, j, u.cells,
         u.germs, u.used, u.good, u.excluded, u.cut, u.depth);
}
