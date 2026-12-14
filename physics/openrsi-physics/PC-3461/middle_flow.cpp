
// Conditional enclosures of all stable caps at fixed m in an interval.
I square(I x) {
  I s = x * x;
  if (s.lo() >= 0)
    return s;
  double h = up(sq(I(x.mag())).hi() * .5);
  return {h, up(h)};
}
I logRatio(I x) {
  // 2 atanh(w), w=(x-1)/(x+1)
  I w = (x - 1) / (x + 1);
  if (w.mag() > .25)
    throw Bad{};
  I a = square(w), f = 1. / I(19.);
  for (int i = 17; i >= 1; i -= 2)
    f = 1. / I(i) + a * f;
  return 2 * w * f + I(0, 0x1p-43);
}
I expSmall(I x) {
  if (x.mag() > .25)
    throw Bad{};
  I v = 1.;
  for (int i = 12; i >= 1; i--)
    v = 1 + x * v / i;
  return v + I(0, 0x1p-53);
}

struct Pars {
  I minT, m, z, d, L0, J0, K, a, b, O2;
  explicit Pars(I mm, I T0)
      : minT(T0.lo()), m(mm), z(3 * m - 1), d(root(z)), L0(2 - 2 * m),
        J0(2 - 4 * m), K(m * m * m * L0 * L0 * J0), a(3 * m / (4 - 2 * m)),
        b(sq(a) / 6 + .125), O2(6 - 8 * m) {}
};
// One physical inequality restricts all coordinates of the frame.
// The state may be narrowed. Its tangent enclosure is retained unchanged.
bool restrictLinear(Box &u, int index, double lower, double upper) {
  double h[5]{}, mid[5]{};
  bool changed = false;
  for (int j = 0; j < 5; j++) {
    double f = u.b[j][index];
    h[j] = u.r[j];
    if (abs(f) < 1.e-8)
      continue;
    double r = 0;
    for (int k = 0; k < 5; k++)
      if (k != j)
        r += abs(u.b[k][index]) * u.r[k];
    I other(u.c[index], wide(r));
    I s = (I(lower) - other) / f, t = (I(upper) - other) / f;
    if (f < 0)
      std::swap(s, t);
    double lo = max(s.lo(), -u.r[j]), hi = min(t.hi(), u.r[j]);
    if (lo > hi)
      throw Drop{};
    if (hi - lo < 1.86 * u.r[j]) {
      mid[j] = .5 * (hi + lo);
      h[j] = up(max(hi - mid[j], mid[j] - lo));
      changed = true;
    }
  }
  if (!changed)
    return false;
  V err{};
  for (int i = 0; i < 5; i++) {
    I v = u.c[i];
    for (int k = 0; k < 5; k++)
      v = v + I(u.b[k][i]) * mid[k];
    u.c[i] = v.x;
    err[i] = v.r;
  }
  MI invb = invert(u.b);
  for (int j = 0; j < 5; j++) {
    double r = h[j];
    for (int i = 0; i < 5; i++)
      r += invb[j][i].mag() * err[i];
    u.r[j] = wide(r);
  }
  return true;
}

I reconstruct(VI s) {
  auto [r, p, l, h, j] = s;
  return (4 - l - j + 4 * r * p - (2 * (square(p) + p * h + square(h))) / 3) /
         6;
}
void clip(Box &u, const Pars &c) {
  auto s = u.state();
  auto [r, p, l, h, j] = s;
  if (p.hi() < 0 || r.hi() < -1 || l.hi() <= 0 || j.hi() <= 0 ||
      (l * j - c.L0 * c.J0).hi() < 0)
    throw Drop{};
  I g = reconstruct(s);
  if (r.lo() < .1) {
    I b = 2 * c.a, A = .25 - square(b) / 12;
    I H = c.d / root(I(2.)) *
          (1 + (3 - b) * (g / c.m - 1) / 4 + (1 - b) * (l / c.L0 - 1) / 4);
    if ((r - b * (h + p * .5) / 6 - A * p / 2 + H).hi() < 0)
      throw Drop{};
  }
  if (g.lo() >= 1 || g.hi() <= 0 ||
      (g * g * g * l - c.m * c.m * c.m * c.L0).lo() > 0)
    throw Drop{};
  if (r.hi() <= 1 && p.lo() > .1) {
    I t = p.lo();
    I X = t * (1 - 1 / root(1 + 4 * t));
    I v = 1.;
    for (int k = 6; k >= 1; k--)
      v = 1 + X * v / k;
    if ((c.minT * v).lo() > 1 || (l * j - v * c.L0 * c.J0).hi() < 0 ||
        (g * g * g * l * v - c.m * c.m * c.m * c.L0).lo() > 0)
      throw Drop{};
  }
  double maxp = p.hi();
  if ((2 * g - j).lo() > 0 && l.lo() > .75) {
    // Convex in the log volume at fixed L, increasing up to its upper limit.
    I den = 4 * r - 2 * (p + h) / 3;
    if (den.lo() > 0) {
      I x = min(l.lo(), c.L0.lo());
      I A = (4 * c.m * c.L0 / 3 + c.J0 * c.L0) / (x * x * x);
      I q = A * square(l - c.L0) + 2 * square(h) / 3;
      maxp = min(maxp, (q / den).hi());
    }
  }
  if (maxp < 0)
    throw Drop{};
  if (p.lo() < 0 || maxp < p.hi())
    restrictLinear(u, 1, 0, maxp);
}
double lowerAbs(I x) { return max(x.lo(), (-x).lo()); }
bool cone(const Box &u, const Pars &c) {
  auto S = u.state();
  auto [r, p, l, h, j] = S;
  auto [dr, dp, dl, dh, dj] = u.tangent();
  if (r.lo() < .08 || p.hi() > .15 || (l - c.L0).mag() > .22 || h.mag() > .25)
    return false;
  I G = reconstruct(S);
  I Gt = (-dl - dj + 4 * (dr * p + r * dp) -
          2 * ((2 * p + h) * dp + (p + 2 * h) * dh) / 3) /
         6;
  I sqrt2 = root(I(2));
  try {
    // The constraint gives two independent enclosures of u.
    I U = logRatio(c.J0 * c.L0 / (l * j));
    I W = logRatio(l / c.L0);
    I e = -(W + c.J0 / (4 - 2 * c.m) * U) / 3;
    I chi = c.a * e - c.b * U;
    I f = sqrt2 * expSmall(-chi) / c.d;
    I E = e / c.z, et = -(h + c.J0 / (4 - 2 * c.m) * p) / 3;
    I R = f * (r + c.a * et - c.b * p);
    I Z = f * c.d * et / c.z;
    if ((U / c.z).lo() < -.299999 || R.lo() < .300001 || R.hi() > 1.249999)
      return false;
    auto energy = [&](I E0, I Z0) {
      return square(Z0) + c.O2 * square(E0) + c.d * R * E0 * Z0;
    };
    double e2 = energy(E, Z).hi();
    if (e2 > .144399)
      return false;
    I dU = -dj / j - dl / l;
    I dU2 = 3 * Gt / G + dl / l;
    if (dU2.r < dU.r)
      dU = dU2;
    I de = -(dl / l + c.J0 / (4 - 2 * c.m) * dU) / 3;
    I dchi = c.a * de - c.b * dU;
    I det = -(dh + c.J0 / (4 - 2 * c.m) * dp) / 3;
    I dZ = f * c.d * (det - et * dchi) / c.z;
    I dR = f * (dr + c.a * det - c.b * dp) - R * dchi;
    I dP = f * (dp - p * dchi) / c.z;
    double v = lowerAbs(dP);
    double de2 = energy(de / c.z, dZ).hi();
    auto pass = [&](double r0, double s0, double x, double y) {
      return R.lo() > r0 + 1.e-7 && e2 < s0 * s0 - 1.e-7 && v > 1.e-50 &&
             dR.mag() < (y - 1.e-7) * v && de2 < (x * x - 1.e-7) * v * v;
    };
    // The tapered rows of MID_CONE section 6, in hundredths.
    static constexpr int rows[][4] = {
        {89, 38, 16, 45},  {89, 35, 16, 60},  {89, 30, 16, 75},
        {89, 24, 16, 100}, {89, 20, 16, 150}, {85, 33, 16, 55},
        {85, 28, 16, 75},  {80, 25, 16, 75},  {80, 22, 16, 100},
        {80, 17, 16, 150}, {70, 19, 16, 100}, {60, 15, 16, 100},
        {55, 13, 15, 100}, {50, 12, 13, 100}, {45, 10, 12, 100},
        {40, 8, 10, 100},  {35, 7, 9, 100},   {30, 6, 7, 100}};
    for (auto &row : rows) {
      auto [r0, s0, x, y] = row;
      if (R.lo() > r0 * .01 + 1.e-7 && e2 < s0 * s0 * .0001 - 1.e-7 &&
          v > 1.e-50 && dR.mag() < (y * .01 - 1.e-7) * v &&
          e2 * de2 < (x * x * .0001 - 1.e-7) * v * v)
        return true;
    }
    return pass(.80, .20, .4, .75) || pass(.45, .09, .45, .75) ||
           pass(.60, .14, .45, .75) || pass(.87, .24, .4, .5) ||
           pass(.80, .15, .65, 1.) || pass(.80, .10, .8, 1.5);
  } catch (Bad &) {
    return false;
  }
}
struct Input {
  I X, t, m;
};
Box start(Input in, int dir, int N = 15, double cut = .25) {
  auto [X, t, m] = in;
  auto c = initial(N, cut, I(X.x), I(t.x), I(m.x));
  auto d = initial(N, cut, AD(X, 1, 0, 0), AD(t, 0, 1, 0), AD(m, 0, 0, 1));
  Box u{};
  u.r = {X.r, t.r, m.r, 0., 0.};
  u.s = {1., 0., 0., 0., 0.};
  End e{};
  for (int j = 0; j < 5; j++) {
    c[j].check();
    d[j].u.check();
    d[j].v.check();
    d[j].w.check();
    e.c[j] = c[j].x;
    e.b[0][j] = d[j].u.x;
    e.b[1][j] = d[j].v.x;
    e.b[2][j] = d[j].w.x;
    e.e[j] = wide(c[j].r + X.r * d[j].u.r + t.r * d[j].v.r + m.r * d[j].w.r);
    e.d[j] = d[j].u.r;
  }
  if (dir == 1) {
    // Keep c fixed. Re-center the first frame vector on the new
    // direction and compensate its tilt in the second radius.
    I V = -logRatio(root(t)) * 2;
    I B = -logRatio(root(root(X))) * 4 + I(.0390625, .0390625) * square(V);
    I slope = t * V / (X * B);
    u.r[1] = up(t.r + X.r * slope.mag());
    for (int i = 0; i < 5; i++) {
      I w = d[i].u + slope * d[i].v;
      e.b[0][i] = w.x;
      e.d[i] = w.r;
      e.e[i] = wide(e.e[i] + X.r * w.r + X.r * slope.mag() * d[i].v.r);
    }
  }
  double best = 0;
  int a = 0, b = 1, f = 2;
  for (int i = 0; i < 3; i++)
    for (int j = i + 1; j < 4; j++)
      for (int k = j + 1; k < 5; k++) {
        V x = e.b[0], y = e.b[1], z = e.b[2];
        double det = x[i] * (y[j] * z[k] - y[k] * z[j]) +
                     x[j] * (y[k] * z[i] - y[i] * z[k]) +
                     x[k] * (y[i] * z[j] - y[j] * z[i]);
        if (abs(det) > best) {
          best = abs(det);
          a = i;
          b = j;
          f = k;
        }
      }
  int k = 3;
  for (int i = 0; i < 5; i++)
    if (i != a && i != b && i != f)
      e.b[k++][i] = 1.;
  return enclose(u, e);
}

struct Test {
  long work = 0, cells = 0, fails = 0, good = 0, excluded = 0, cut = 0,
       germs = 0, used = 0;
  int depth = 0, restarts = 0;

  double mrad = .023;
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
        if (!u.dmode && cone(u, c)) {
          good++;
          return true;
        }
        if (u.t > 75 || u.depth > 65 || (u.dmode && u.t > 10))
          return false;
        int i = std::max_element(u.r.begin(), u.r.end()) - u.r.begin();
        if (u.r[i] > mrad * (u.t < 3 ? 3 : 1)) {
          if (u.r[i] > .26 || (maximum(u.r) > .12 && u.depth == 0))
            return false;
          return solve(split(u, i, false), c) && solve(split(u, i, true), c);
        }
        double h = step(u);
        auto q = enclose(u, advance(u, h));
        q.t = u.t + h;
        u = q;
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
      int N = max(j.X.r, j.t.r) < 1.e-6 ? 28 : 16;
      Box u = start(j, dir, N, (j.X.x > 1.625) ? .125 : .25);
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

    if (t.lo() > .99988) {
      cut++;
      return true;
    }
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
        long n = good;
        if (test(a, c, 0) && (good == n || test(a, c, 1)))
          return true;
      }
    }

    if (depth0 >= 55 || min(X.r, t.r) <= 0x1p-31 || ++restarts > 1500000) {
      if (fails++ < 8)
        printf("FAIL X%.15g±%.3g t%.15g±%.3g m%.9g±%.3g steps%ld lev%d\n", X.x,
               X.r, t.x, t.r, m.x, m.r, work, depth0);
      return false;
    }
    bool ok = true;
    I &v = m.r > max(X.r, t.r) * .15 ? a.m : X.r * 1.5 >= t.r ? a.X : a.t;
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
  int i = std::atoi(argv[1]), j = std::atoi(argv[2]), k = std::atoi(argv[3]);
  if (i < 2 || i >= (j < 8 ? 32 : 28) || j < 6 || j >= 16 || k < 0 ||
      k >= (j < 8 ? 1 : 4))
    return 2;
  // Each job takes integer grid indices. All three endpoints are dyadic.
  I m = (j < 8 ? I(7. / 16, 0x1p-13)
               : I(7. / 16 + (2 * k - 3) * 0x1p-12, 0x1p-12));
  Input box{{(i + .5) / 8, .0625}, {(j + .5) / 16, .03125}, m};
  Test test;
  bool ok = test.cover(box);
  test.report();
  return ok ? 0 : 1;
}
