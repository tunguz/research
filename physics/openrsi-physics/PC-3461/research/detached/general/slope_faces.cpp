// Shared linear, quadratic and frame columns for conditioning on F=Lp.
// This specializes the method of volume_cut.cpp to column 4 of the raw solver.
I impose(I x, I y) {
  double l = max(x.lo(), y.lo()), h = min(x.hi(), y.hi());
  if (l > h)
    throw Drop{};
  return I(l) + I(.5, .5) * (I(h) - l);
}
I viaPressure(const Box &u, int i, I f) {
  double num = 0, den = 0;
  for (int j = 0; j < 15; j++) {
    double k = j < 9 ? u.h[j] : u.r[j - 9];
    double v = j < 9 ? u.a[j][4] : u.b[j - 9][4];
    double w = j < 9 ? u.a[j][i] : u.b[j - 9][i];
    num += k * k * v * w;
    den += k * k * v * v;
  }
  double b = den > 1.e-50 ? num / den : 0;
  I a = I(u.c[i]) + b * (f - u.c[4]);
  double h = 0;
  for (int j = 0; j < 15; j++) {
    double k = j < 9 ? u.h[j] : u.r[j - 9];
    double v = j < 9 ? u.a[j][4] : u.b[j - 9][4];
    double w = j < 9 ? u.a[j][i] : u.b[j - 9][i];
    h += k * (I(w) - b * I(v)).mag();
  }
  return a + I(0, wide(h));
}
int sect;
long cells = 0, steps = 0, proved = 0, excluded = 0;
int depth = 0;
bool cone(const Box &u, I dK) {
  auto [r, G, a, l, f, B] = u.state();
  if (r.hi() < 0 || l.lo() < .55 || l.hi() > 1.5 || f.lo() > .1 || G.lo() < .3)
    return false;
  auto [dr, dG, da, dl, df, dB] = u.tangent();

  static Pars c(I(.5 - 0x1p-33, 0x1p-33), 0.);
  // On a stable shot p>=0. The sharper cut below applies because
  // K<=2^-47, G>=1/4 and L>3/4 guarantee 2G>J.
  f = impose(f, I(.5, .5) * f.hi());
  for (int it = 0; it < 3; it++) {
    r = impose(r, viaPressure(u, 0, f));
    G = impose(G, viaPressure(u, 1, f));
    a = impose(a, viaPressure(u, 2, f));
    l = impose(l, viaPressure(u, 3, f));
    if (it == 2)
      break;
    I p = f / l, h = p - 3 * a;
    I den = 4 * r - 2 * (p + h) / 3;
    if (den.lo() <= 0 || l.lo() <= .75 || G.lo() < .25)
      break;
    I x = min(l.lo(), c.L0.lo());
    I A = (4 * c.m * c.L0 / 3 + c.J0 * c.L0) / (x * x * x);
    f = impose(f, I(.5, .5) * l *
                      ((A * square(l - c.L0) + 2 * square(h) / 3) / den));
  }
  I p = f / l, h = p - 3 * a, dp = (df - p * dl) / l, dh = dp - 3 * da;
  I W = logRatio(l / c.L0), U = 3 * logRatio(G / c.m) + W;
  if ((U / c.z).lo() < -.299999)
    return false;
  I t = c.J0 / (4 - 2 * c.m), e = -(W + t * U) / 3, E = e / c.z,
    et = -(h + t * p) / 3;
  I chi = c.a * e - c.b * U, k = root(I(2)) * expSmall(-chi) / c.d;
  I R = k * (r + c.a * et - c.b * p), Z = k * c.d * et / c.z;
  if (R.lo() < .800001 || R.hi() > 1.249999)
    return false;
  auto energy = [&](I A, I B) {
    return square(B) + c.O2 * square(A) + c.d * R * A * B;
  };
  double e2 = energy(E, Z).hi();
  if (e2 > .036099)
    return false;
  I dU = 3 * dG / G + dl / l, de = -(dl / l + t * dU) / 3,
    dchi = c.a * de - c.b * dU;
  I det = -(dh + t * dp) / 3, dZ = k * c.d * (det - et * dchi) / c.z;
  I dR = k * (dr + c.a * det - c.b * dp) - R * dchi,
    dP = k * (dp - p * dchi) / c.z;
  I lambda = dK / (c.m * c.m * c.m * sq(c.L0) * sq(c.z));
  double v = dP.lo(), de2 = energy(de / c.z, dZ).hi();
  if (v < 1.e-48 || v > 1.e48)
    return false;
  if (R.lo() > .870001 && e2 < .022499 && dR.mag() < .749999 * v &&
      de2 < .422499 * v * v && lambda.hi() < .499999 * v)
    return true;
  if (R.lo() > .870001 && e2 < .036099 && dR.mag() < .499999 * v &&
      de2 < .202499 * v * v && lambda.hi() < .249999 * v)
    return true;
  return R.lo() > .800001 && e2 < .009999 && dR.mag() < 1.499999 * v &&
         de2 < .639999 * v * v && lambda.hi() < .999999 * v;
}
bool trial(I M, I s, int &k) {
  I h(0x1p-47, 0x1p-47), g = (sect % 2 == 0) ? M : s;
  I P = sect < 2 ? (sect == 0 ? s : M) : h;
  I D = sect >= 2 ? (sect == 2 ? s : M) : h;
  I dK = 2 * g * (D + 2 * (1 - g) * P);
  auto q = seed(g, P, D, 28, sect == 3 ? .375 : sect == 1 ? .25 : .15625);
  for (k = 0; k < 340; k++) {
    ++steps;
    auto [r, G, a, L, F, B] = q.state();
    if (r.hi() < -.75 || G.lo() >= 1 || G.hi() <= 0 || F.hi() < 0 ||
        L.hi() <= 0 || (8 * G * G * G * L).lo() > 1 ||
        ((r + a / 2).hi() < 0 && (2 * sq(r + a / 2) - G).lo() > 0)) {
      excluded++;
      return true;
    }
    try {
      if (cone(q, dK)) {
        proved++;
        return true;
      }
    } catch (Bad &) {
    } catch (Drop &) {
      excluded++;
      return true;
    }
    if (maximum(q.r) > .15 || maximum(q.s) > 1.e18)
      break;
    double v = max({abs(q.c[0]), abs(q.c[2]), abs(q.c[3])});
    q = advance(q, v > 8       ? .015625
                   : v > 3     ? .03125
                   : v > 1.75  ? .0625
                   : v > 1.125 ? .125
                               : .25);
  }
  return false;
}
bool cover(I M, I s, int lev = 0) {
  depth = max(depth, lev);
  ++cells;
  if (M.hi() < (sect == 2 ? 32 : 64) * s.lo()) {
    excluded++;
    return true;
  }
  int k = 0;
  try {
    if (trial(M, s, k))
      return true;
  } catch (Bad &) {
  }
  if (lev > 50 || cells > 100000) {
    printf("FAIL M %.15g+%.6g s %.15g+%.6g k%d ", M.x, M.r, s.x, s.r, k);
    return false;
  }
  // The split heuristic has no bearing on the cover. Both halves must pass.
  I &a = M.r > s.r * pow(s.x, -.382) ? M : s;
  double center = a.x;
  a.r *= .5;
  for (int d : {-1, 1}) {
    a.x = center + d * a.r;
    assert(a.x - center == d * a.r);
    if (!cover(M, s, lev + 1))
      return false;
  }
  return true;
}
}
int main(int argc, char **argv) {
  using namespace raw;
  assert(std::fegetround() == FE_TONEAREST);
  if (argc != 4)
    return 2;
  sect = atoi(argv[1]);
  int power = atoi(argv[2]);
  constexpr int bins = 2;
  int j = atoi(argv[3]);
  assert(sect >= 0 && sect <= 3 && j >= 0 && j < bins);
  assert(power >= (sect == 0 ? 7 : sect == 2 ? 6 : 5) && power <= 25);
  double sR = std::ldexp(.5 / bins, -power);
  I s(sR * (2 * bins + 2 * j + 1), sR);
  double lo = power >= 8 ? (sect == 1 ? 1.5 : .75) : (sect == 2 ? .25 : .5);
  double hi = sect % 2 == 0 ? 1. : sect == 1 ? 3. : 4.;
  I M((lo + hi) / 2, (hi - lo) / 2);
  bool ok = cover(M, s);
  printf("sector %d power %d tile %d cells %ld good %ld excluded %ld steps %ld "
         "depth %d\n",
         sect, power, j, cells, proved, excluded, steps, depth);
  return !ok;
}
