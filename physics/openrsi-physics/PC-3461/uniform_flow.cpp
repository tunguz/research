I logarithm(I v) {
  int n = 0;
  while (v.lo() < .7 || v.hi() > 1.5) {
    if (++n > 6)
      throw Bad{};
    v = root(v);
  }
  return (1 << n) * logRatio(v);
}
// The initial angular parameter stays one of the original Taylor variables.
I centered(const Box &u, const Pars &c, int index) {
  I ref = index == 2 ? c.L0 : c.J0;
  double factor = index == 2 ? 2 : 4;
  I a = u.c[index] - (2. - factor * I(c.m.x));
  double radius = a.r;
  for (int j = 0; j < 9; j++) {
    I v = u.a[j][index];
    if (j == 2)
      v = v + factor;
    radius += v.mag() * u.h[j];
  }
  for (int j = 0; j < 5; j++)
    radius += abs(u.b[j][index]) * u.r[j];
  return logRatio(1 + I(a.x, wide(radius)) / ref);
}
I clampI(I a, double lo, double hi) {
  lo = max(lo, a.lo());
  hi = min(hi, a.hi());
  if (lo > hi)
    throw Drop{};
  return I((lo + hi) * .5,
           up((hi - lo) * .5 + roundbound(max(abs(hi), abs(lo)))));
}
bool slowCut(const Box &u, const Pars &c, bool outer) {
  if (c.d.hi() > .30 - 1e-9 || u.t < 3.)
    return false;
  try {
    auto [r, p, l, h, j] = u.state();
    auto [dr, dp, dl, dh, dj] = u.tangent();
    I W = centered(u, c, 2), V = -logarithm(c.minT), M0 = V / c.z;
    I raw = (W + centered(u, c, 4)) / c.z;
    if (outer && raw.hi() > 1.999999999) {
      return false;
    }
    I M = clampI(raw, 0., min(2., M0.hi()));

    double cap = min(2., min(M0.hi(), raw.hi()));
    I U = -M * c.z;
    I q = c.J0 / (4 - 2 * c.m), e = -(W + q * U) / 3, E = e / c.z,
      et = -(h + q * p) / 3;
    I chi = c.a * e - c.b * U, f = root(I(2)) * expSmall(-chi) / c.d;
    I R = f * (r + c.a * et - c.b * p), P = f * p / c.z, Z = f * c.d * et / c.z;
    if (R.hi() > 1.199999999 || P.hi() > 1.999999999 || E.mag() > 1.499999999)
      return false;
    I dU = -dj / j - dl / l, de = -(dl / l + q * dU) / 3, dE = de / c.z;
    I dchi = c.a * de - c.b * dU, det = -(dh + q * dp) / 3;
    I dZ = f * c.d * (det - et * dchi) / c.z, dP = f * (dp - p * dchi) / c.z;
    I dR = f * (dr + c.a * det - c.b * dp) - R * dchi;
    I B = Z + c.d * R * E / 2, Y = P + 1.5 * c.d * E * B;
    I dX = dU / c.z + 1.5 * c.z * E * dE, dB = dZ + c.d * (R * dE + E * dR) / 2,
      dY = dP + 1.5 * c.d * (B * dE + E * dB);
    I h0 = 6 * c.m * (1 - c.m) / (2 - c.m) * M;
    I lam = (1 - h0 / 4) / root(1 - h0 / 6);
    I D = dY + lam * dX;
    double v = lowerAbs(D);
    if (v < 1e-12)
      return false;
    I angular = (c.O2 - c.z * square(R) / 4) * square(dE) + square(dB);
    auto pass = [&](double d, double K, double C, double a, double b) {
      return c.d.hi() < d - 1e-9 && dX.mag() < (K - 1e-8) * v &&
             (Y * dR).mag() < (a - b * sqrt(cap) - 1e-8) * v &&
             angular.hi() * cap < (C * C - 1e-8) * v * v;
    };
    return (cap <= 1.19999999 && pass(.30, 1.19, 1.72, 3.10, 1.81)) ||
           (cap <= 1.49999999 && (pass(.28, 1.18, 1.75, 3.40, 2.) ||
                                  pass(.25, 1.35, 2., 3.90, 2.25))) ||
           pass(.25, 1.14, 2., 3.70, 2.20) || pass(.2, 1.5, 2.85, 4.65, 2.65) ||
           pass(.19, 1.75, 3.4, 5.2, 3.05) || pass(.17, 2.05, 4.4, 6.4, 3.85) ||
           pass(.15, 2.5, 5.8, 7.8, 4.7) || pass(.13, 3, 7.2, 9.9, 6.01) ||
           pass(.12, 3.8, 10., 13.5, 8.2) || pass(.11, 4.5, 10.4, 13.9, 8.23) ||
           pass(.1, 5., 13.3, 18., 10.5) || pass(.08, 8.5, 19.5, 25.1, 14.9);
  } catch (Bad &) {
    return false;
  }
}
struct Test {
  bool outer = false, last = false;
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
    if (last)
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
        if (++work > 500)
          return false;
        clip(u, c);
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
    bool ok = false;
    try {
      germs++;
      Box u = start(j, dir, 16,
                    outer && j.X.hi() > 3              ? .015625
                    : j.X.lo() < .375 || j.X.hi() > 3. ? .0625
                    : j.X.lo() < .5 || j.X.hi() > 2.   ? .125
                                                       : .25);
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
    I X = a.X, t = a.t, m = a.m, z = 3 * m - 1;
    I V = -logarithm(t), g = m * X * root(t),
      l = (2 - 2 * m) / (X * X * X * root(t)),
      j = (2 - 4 * m) * X * X * X / root(t);
    if ((outer ? (logarithm(X).mag() < (5 * V / 6).lo() || (V - 2 * z).hi() < 0)
               : ((V - 2 * z).lo() > 0 || (1296 * V - z).hi() < 0)) ||
        g.lo() >= 1 ||
        (g / 2 + 3 * (2 * m * (1 - m)) / (16 * X * X)).lo() > 1 ||
        (6 * g + l + j).hi() < 4) {
      ++cut;
      return true;
    }
    if (outer) {
      // At c=+1 and c=-1 the two affine comparisons are polynomial.
      I P = 2 * m * (1 - m) / (X * X),
        D = 2 * m * (1 - m) * (1 - 2 * m) * X / root(t), t3 = t * t * t;
      if (((t - g).hi() < 0 || (2 * (t - g) * (P * t3 - g) - D * t).hi() < 0) &&
          (2 * (1 - g * t) * (P - g * t3) - D * t3).lo() > 0) {
        ++cut;
        return true;
      }
    }
    if (test(a, Pars(m, t), 1))
      return true;
    if (lev > 60 || ++restarts > 250000) {
      if (!fails++)
        printf("FAIL X%.10g±%.3g t%.10g±%.3g m%.10g±%.3g work%ld\n", X.x, X.r,
               t.x, t.r, m.x, m.r, work);
      return false;
    }
    double scale = .55 + .18 / std::max(.002, abs(X.x - 1));
    double peak = max(X.r, m.r * std::min(5., 1.1 + abs(X.x - 1)));
    I &v = t.r * scale > peak ? a.t : peak > X.r ? a.m : a.X;
    double x = v.x;
    v.r *= .5;
    for (int j : {-1, 1}) {
      v.x = x + j * v.r;
      assert(v.x - x == j * v.r);
      if (!cover(a, lev + 1))
        return false;
    }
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
  I m =
      n == 85 ? I(687.4375 / 2048, .5625 / 2048) : I((n + .5) / 256, 1. / 512);
  I v = j >= 100 ? I((j - 100 + .5) / 32., 1. / 64)
                 : I(1 - 3. * std::ldexp(1., j - 15), std::ldexp(1., j - 15));
  Test sol;
  sol.outer = side;
  sol.last = (n == 127);
  for (int i = 4; i < (side ? 136 : 84); i++) {
    sol.restarts = 0;
    if (!sol.cover({I((i + .5) / 16, 1. / 32), v, m})) {
      sol.report();
      return 1;
    }
  }
  sol.report();
  return 0;
}
