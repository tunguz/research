// Fragments of the regularized six-variable physical flow.
// negative_jets.py inserts them into the trijet.py enclosure code.
// Input fields (G,L,J) now store (y,L,E). Local J denotes 2(E-L).
// Section Majorants
  void bilinear(double, const Abs &x, const Abs &y) {
    term(0, 1, x, 0, y, 0);
    term(1, 1, x, 1, y, 2);
    term(2, 1, x, 0, y, 2);
    term(4, 1, x, 0, y, 4);
    term(4, 3, x, 2, y, 5);
    term(5, 1, x, 3, y, 1);
    term(5, .5, x, 3, y, 3);
    term(5, 1, x, 0, y, 5);
    term(5, 1, x, 2, y, 4);
    term(5, 3, x, 2, y, 5);
  }
  void linear(double, const Abs &x) {
    a[0] += 1.5 * x.a[1];
    b[0] += 1.5 * x.b[1];
    a[2] += x.a[1] + .5 * x.a[3];
    b[2] += x.b[1] + .5 * x.b[3];
    a[3] += x.a[4] + 3 * x.a[5];
    b[3] += x.b[4] + 3 * x.b[5];
    a[5] += x.a[3];
    b[5] += x.b[3];
  }
  void axis(const Abs &x, const Abs &y) {
    term(0, 1, x, 0, y, 0);
    term(1, 1, x, 1, y, 2);
    term(2, 1, x, 0, y, 2);
    term(4, 1, x, 0, y, 4);
    term(4, 3, x, 2, y, 5);
    term(5, 1, x, 3, y, 2);
  }

// Section Propagation
    Acc x[9]{};
    for (int j = 0; j <= n; j++) {
      auto &[r, g, z, l, w, h] = a[j];
      auto &[R, G, A, L, W, H] = a[n - j];
      x[0].prod(r, R);
      x[1].prod(g, A);
      x[2].prod(r, A);
      x[3].prod(r, W);
      x[4].prod(z, H);
      x[5].prod(l, G);
      x[6].prod(l, L);
      x[7].prod(r, H);
      x[8].prod(z, W);
    }
    Acc R, A, L, W, H;
    if (n == 0) {
      R.add(-.5);
      A.add(-1.);
    }
    R.add(1.5, a[n][1]);
    R.add(-1, x[0]);
    A.add(1, a[n][1]);
    A.add(.5, a[n][3]);
    A.add(-1, x[2]);
    L.add(1, a[n][4]);
    L.add(-3, a[n][5]);
    W.add(1, x[3]);
    W.add(-3, x[4]);
    H.add(1, x[5]);
    H.add(-1, a[n][3]);
    H.add(.5, x[6]);
    H.add(-1, x[7]);
    H.add(1, x[8]);
    H.add(-3, x[4]);
    double f = h / (n + 1);
    a[n + 1] = {R.finish(f, u), x[1].finish(f, u), A.finish(f, u),
                L.finish(f, u), W.finish(f, u),    H.finish(f, u)};
  }

// Section Initial data
Box start(Input in, I m, I t, int N, double cut, Shear sh) {
  auto [G, L, E] = in;
  G = sh.eval(in);
  I J = 2 * (E - L);
  auto bisect = [&](bool lower) {
    double l = 0, r = .5;
    for (int i = 0; i < 18; i++) {
      double y = (l + r) * .5;
      I x = y;
      I f = 4 * (1 - x) * (G * G * G * L - x * x * x) - J * x * x * x;
      if (lower ? f.lo() > 0 : f.hi() > 0)
        l = y;
      else
        r = y;
    }
    return lower ? l : r;
  };
  I a = bisect(true), b = bisect(false);
  I h = (a + b) * .5 + I(0, 1) * (b - a) * .5;
  I t0 = 1 / (1 + J / (4 * (1 - h)));
  I chi = (2 - t0) / (3 + h * (1 - t0) / (1 - h));
  I Cc(-.4375, .0625);
  try {
    I B = logarithm(t0 * (2 * m * m * m * (1 - m)) / (G * G * G)) / 3;
    I vmax = -logarithm(I(min(.125, t.hi())));
    I invV(0.);
    if (t.lo() > 0) {
      I a = inv(vmax), b = -inv(logarithm(I(t.lo())));
      invV = (a + b) * .5 + I(0, 1) * (a - b) * .5;
    } else
      invV = I(.5, .5) / vmax;
    I d = B * invV - I(1.) / 3;
    I lo = max(Cc.lo(), d.lo()), hi = min(Cc.hi(), d.hi());
    if (lo.x > hi.x)
      throw Bad{};
    Cc = (lo + hi) * .5 + I(0, 1) * (hi - lo) * .5;
  } catch (Bad &) {
  }
  I S = chi + Cc;
  Box u{};
  I D = (G + 3 * (I(sh.a) + sh.b) * L) * S - sh.a * L - sh.b * (2 * L - E);
  I de = (2 - 3 * S) * L - E;
  u.slope = {D, L * (1 - 3 * S), de};
  if (D.hi() < -.001 || D.lo() > .001) {
    u.slope = {1., L * (1 - 3 * S) / D, de / D};
  }
  u.w = {u.slope[0].mag(), u.slope[1].mag(), u.slope[2].mag()};
  u.h = {in.G.r, L.r, E.r};
  // The third independent coordinate is E, even though its field is named J.
  assert(u.h[0] == in.G.r && u.h[1] == in.L.r && u.h[2] == in.J.r);
  for (int k = 0; k < 3; k++)
    if (u.w[k] > 1.e9 || u.h[k] > 2)
      throw Bad{};
  for (int k = 0; k < 6; k++) {
    int i = ii[k], j = jj[k];
    u.h[3 + k] = up(u.h[i] * u.h[j]);
    u.w[3 + k] = up(u.h[i] * u.w[j] + u.h[j] * u.w[i]);
  }
  T g{}, l{}, j{};
  I C = sh.center(in);
  g.x = C.x;
  g.r = C.r;
  g.a[1] = sh.a;
  g.a[2] = sh.b;
  l.x = L.x;
  I Jc = 2 * (I(E.x) - L.x);
  j.x = Jc.x;
  j.r = Jc.r;
  g.a[0] = l.a[1] = 1.;
  j.a[2] = 2.;
  j.a[1] = -2.;
  g.bounds(u);
  l.bounds(u);
  j.bounds(u);
  JT y[32]{};
  assert(N >= 8 && N <= 30);

  Acc R0, A0, W0, H0, GL, LL;
  R0.add(3, g);
  R0.add(-1.);
  A0.add(1, g);
  A0.add(-1.);
  A0.add(.5, l);
  GL.prod(g, l);
  LL.prod(l, l);
  W0.add(6, GL);
  W0.add(1, LL);
  W0.add(-4, l);
  W0.add(1, j);
  T a0 = A0.finish(.5, u);
  H0.prod(l, a0);
  y[0] = {R0.finish(1. / 6, u), g, a0, l, W0.finish(.25, u), H0.finish(1., u)};
  const double f = cut * cut;
  for (int n = 1; n <= N; n++) {
    Acc RR, GA, RA, RW, AH;
    for (int i = 0; i < n; i++) {
      auto &[r, g, a, l, w, h] = y[i];
      auto &[R, G, A, L, W, H] = y[n - 1 - i];
      RR.prod(r, R);
      GA.prod(g, A);
      RA.prod(r, A);
      RW.prod(r, W);
      AH.prod(a, H);
    }
    auto &[r, g, a, l, w, h] = y[n];
    Acc R, A, L, W, H;
    L.add(1, y[n - 1][4]);
    L.add(-3, y[n - 1][5]);
    l = L.finish(f / (2 * n), u);
    g = GA.finish(f / (2 * n), u);
    W.add(1, RW);
    W.add(-3, AH);
    w = W.finish(f / (2 * n), u);
    R.add(1.5, g);
    R.add(-f, RR);
    r = R.finish(1. / (2 * n + 3), u);
    A.add(1, g);
    A.add(.5, l);
    A.add(-f, RA);
    a = A.finish(1. / (2 * n + 2), u);
    for (int i = 0; i <= n; i++)
      H.prod(y[i][3], y[n - i][2]);
    h = H.finish(1., u);
  }
  Abs all, rem, e;
  for (int n = 0; n <= N; n++) {
    Abs x;
    x.add(y[n]);
    all.add(y[N - n]);
    rem.axis(x, all);
    if (n == N) {
      rem.a[3] += x.a[4] + 3 * x.a[5];
      rem.b[3] += x.b[4] + 3 * x.b[5];
    }
  }
  all.grow(1.);
  rem.grow(1.);
  for (int it = 0;; it++) {
    Abs v = rem;
    v.axis(e, all);
    v.axis(all, e);
    v.axis(e, e);
    v.a[3] += e.a[4] + 3 * e.a[5];
    v.b[3] += e.b[4] + 3 * e.b[5];
    for (auto m : {&v.a, &v.b}) {
      auto &[r, g, a, l, w, h] = *m;
      g = wide(f * g / (2 * N + 2));
      l = wide(f * l / (2 * N + 2));
      w = wide(f * w / (2 * N + 2));
      r = wide((1.5 * g + f * r) / (2 * N + 5));
      a = wide((g + .5 * l + f * a) / (2 * N + 4));
      h = wide(h);
    }
    if (e.dominates(v))
      break;
    if (it > 15)
      throw Bad{};
    e = v;
    e.grow(1.25);
  }
  for (int i = 0; i < 6; i++) {
    Acc w;
    double a = i != 1 && i != 3 ? cut : 1.;
    if (i == 0)
      w.add(1. / cut);
    for (int j = 0; j <= N; j++)
      w.add(a, y[j][i]);
    T out = w.finish(1., u);
    u.c[i] = out.x;

    for (int k = 0; k < 9; k++) {
      u.a[k][i] = out.a[k];
    }
    u.r[i] = wide(out.r + a * e.a[i]);
    u.s[i] = wide(out.d + a * e.b[i]);
    u.b[i][i] = 1.;
  }
  return u;
}

// Section Cuts
void clip(Box &u, const Pars &c) {
  auto [r, g, a, l, w, n] = u.state();
  if (r.hi() < -1 || g.lo() >= 1 || g.hi() <= 0 || l.hi() <= 0 || w.hi() < 0 ||
      (g * g * g * l - c.m * c.m * c.m * c.L0).lo() > 0)
    throw Drop{};
  if (l.lo() <= 0)
    return;
  I p = w / l, h = p - 3 * a;
  I j = 4 - l - 6 * g + 4 * r * p - 2 * (square(p) + p * h + square(h)) / 3;

// Section Cone input
bool cone(const Box &u, const Pars &c) {
  auto [r, G, a, l, w, n] = u.state();
  if (l.lo() <= 0 || r.lo() < .001 || (l - c.L0).mag() > .22)
    return false;
  I p = w / l, h = p - 3 * a;
  if (p.hi() > .15 || h.mag() > .25)
    return false;
  auto [dr, Gt, da, dl, dw, dn] = u.tangent();
  I dp = (dw - p * dl) / l, dh = dp - 3 * da;

// Section Cover
struct Test {
  Shear sh{};
  double alpha = 0, beta = 0, dist = 0;
  int prefer = -1;
  void choose(const Box &u) {
    double score = 0;
    dist = u.t;
    int id = 1;
    for (int i = 0; i < 6; i++)
      if (abs(u.a[0][i]) > 2 * abs(u.a[0][id]))
        id = i;
    if (abs(u.a[0][id]) > .0001) {
      alpha = -u.a[1][id] / u.a[0][id];
      beta = -u.a[2][id] / u.a[0][id];
    } else
      alpha = beta = 0;
    for (int j = 0; j < 3; j++) {
      double e = 0;
      for (int i = 0; i < 6; i++)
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
    return d > 5 ? .0625 : d > 1.25 ? .125 : .25;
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
      Box u = start(j, c.m, t, 16, .5, sh);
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
    auto [G, L, E] = a;
    I J = 2 * (E - L);
    G = sh.eval(a);
    if (J.hi() < 0 || G.hi() < .375 || G.lo() > 1) {
      ++cut;
      return true;
    }
    prefer = -1;
    dist = 0;
    I P = G * L, K = G * G * P * J;
    if (((6 * G + L - 4) * L + J).hi() < 0 || K.lo() > .03 || P.lo() > .125 ||
        (J * G).lo() > 1) {
      ++cut;
      return true;
    }
    auto bisect = [&](bool lower) {
      double l = .40625, r = .5;
      for (int i = 0; i < 18; i++) {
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
    if (t.lo() > .125) {
      ++cut;
      return true;
    }
    {
      double upper = min(.125, t.hi());
      I a1 = root(root(I(upper))), w = root(a1), alpha = w * a1;
      if ((2 * (1 - G * alpha) * (A - G * G * G * w) - J * G * G * G * .5 * w)
              .lo() > 0) {
        ++cut;
        return true;
      }
    }
    if (t.lo() > 0) {
      I alpha = root(t);
      if ((2 * (1 - G * alpha) * (A - G * G * G * alpha) -
           J * G * G * G * .5 * alpha)
              .hi() < 0) {
        ++cut;
        return true;
      }
      try {
        if ((-logarithm(t) - 6 * (3 * m - 1)).hi() < 0) {
          ++cut;
          return true;
        }
      } catch (Bad &) {
      }
    }
    if (test(a, Pars(m, t), t))
      return true;
    if (lev > 90 || ++restarts > 750000) {
      printf("FAIL G%.9g+%.2g L%.9g+%.2g J%.9g+%.2g K%.6g t%.6g depth%d "
             "nodes%ld work%ld\n",
             G.x, G.r, L.x, L.r, J.x, J.r, K.x, t.x, depth, cells, used);
      return false;
    }
    if (dist < 2.)
      prefer = -1;
    if (!sh.a && !sh.b && dist > 4.0 && abs(alpha) < 100000 &&
        abs(beta) < 100000 && a.G.r < .015625) {
      double w = wide(abs(alpha) * a.L.r + abs(beta) * a.J.r);
      if (w > 0.25 * a.G.r && w < 3.8 * a.G.r) {
        sh = {alpha, beta, L.x, E.x};
        // The interval sum bounds the largest absolute y displacement
        // among all eight corners of the unsheared (g,L,E) box.
        I need = I(a.G.r) + I(abs(sh.a)) * L.r + I(abs(sh.b)) * E.r;
        while (a.G.r < G.r + w)
          a.G.r *= 2;
        assert(sh.l == a.L.x && sh.j == a.J.x && a.G.r >= need.hi());
        prefer = 0;
      }
    }
    Shear keep = sh;
    double x = a.G.r * 6, y = L.r / (E.x + .01), z = E.r / (E.x + .01);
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
  if (n < 6 || n > 15 || i < -30 || i > 0 || j < 0 || j >= 4)
    return 2;
  Test u;
  double d = std::ldexp(1., i);
  if (!u.cover({I((n + .5) / 16, 1. / 32), I((j + .5) * d * .5, d * .25),
                i == -30 ? I(d, d) : I(1.5 * d, .5 * d)}))
    return 1;
  printf("PASS %d %d %d %ld %ld %ld %ld %ld %ld %d\n", n, i, j, u.cells,
         u.germs, u.used, u.good, u.excluded, u.cut, u.depth);
}
