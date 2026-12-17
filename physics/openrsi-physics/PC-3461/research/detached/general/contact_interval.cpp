I ang(I m) { return 8 * m * m * m * sq(1 - m) * (1 - 2 * m); }
I mBound(I k) {
  double a = .375, b = .5;
  if (ang(I(a)).lo() < k.hi())
    throw Bad{};
  for (int i = 0; i < 18; i++) {
    double v = (a + b) / 2;
    if (ang(I(v)).lo() > k.hi())
      a = v;
    else
      b = v;
  }
  double c = .375;
  b = .5;
  for (int i = 0; i < 18; i++) {
    double v = (c + b) / 2;
    if (ang(I(v)).hi() < k.lo())
      b = v;
    else
      c = v;
  }
  if (a > b)
    throw Bad{};
  return I((a + b) / 2, (b - a) / 2);
}
bool trial(I sg, I v, I H, int &k) {
  I g, P, D;
  if (ver) {
    g = v;
    I M = sg - tilt * g - shear * (H - ref);
    I Y = H - beta * g;
    if (M.hi() < lo || M.lo() > upM || Y.hi() <= 0 || Y.lo() > .0078125 ||
        (g + Y).lo() > .0078125) {
      excluded++;
      return true;
    }
    P = ver == 1 ? M : Y;
    D = ver == 1 ? Y : M;
  } else {
    P = v;
    g = sg - .5 * P - shear * (H - ref);
    if (g.hi() < lo || g.lo() > 1) {
      excluded++;
      return true;
    }
    D = H - P;
    if (D.hi() <= 0) {
      excluded++;
      return true;
    }
    D = impose(D, I(.5, .5) * D.hi());
  }

  I kv = 2 * g * P * D;
  if (kv.lo() > .0439 || (g * g * P).lo() >= 7. / 128 ||
      (!ver && P.lo() >= 1 / (16 * lo * lo)) || g.lo() >= 1 || D.lo() > 4) {
    excluded++;
    return true;
  }
  bool usable = kv.hi() < .041;
  I m = usable ? mBound(kv) : I(.5);
  Pars c(m, 0.);
  I dK = (ver ? 2. / 512 : 2.) * g * (D + 2 * (1 - g) * P);
  auto q = seed(sg, v, H, 28, ver == 1 ? .3125 : ver == 2 ? .5 : .15625);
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
      if (usable && cone(q, dK, c)) {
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
bool cover(I s, I P, I H, int lev = 0) {
  depth = max(depth, lev);
  ++cells;
  int k = 0;
  try {
    if (trial(s, P, H, k))
      return true;
  } catch (Bad &) {
  }
  if (lev > 58 || cells > 400000) {
    printf("FAIL %.14g±%.5g %.14g±%.5g %.14g±%.5g k=%d ", s.x, s.r, P.x, P.r,
           H.x, H.r, k);
    return false;
  }
  double a0 = (ver ? 2. : .55) * pow(H.x, -.382);
  double v = P.r * std::min(1., (ver ? 1.5 : 1.2) * pow(H.x, .38));
  I &a = s.r > max(v, H.r) * a0 ? s : v > H.r ? P : H;
  double x = a.x;
  a.r *= .5;
  for (int h : {-1, 1}) {
    a.x = x + h * a.r;
    assert(a.x - x == h * a.r);
    if (!cover(s, P, H, lev + 1))
      return false;
  }
  return true;
}
}
int main(int argc, char **argv) {
  using namespace raw;

  assert(argc == 3);
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == std::numeric_limits<double>::min());
  int n = atoi(argv[1]), power = atoi(argv[2]);
  if (power < 0) {
    assert(n >= 8 && n <= 27 && (power == -1 || power == -2));
    ver = -power;
    double r = ldexp(.5, -n);
    ref = 3 * r;
    beta = ver == 1 ? 109. / 256 : 35. / 256;
    tilt = ver == 1 ? 4.75 : 2.75;
    shear = round(2.5 * pow(ref, -.382)) - 4;
    assert(shear >= 0 && shear < 8192);
    lo = ver == 1 ? 1.5 : .75;
    upM = ver == 1 ? 2.75 : 4;
    double t = min(ver == 1 ? 8 * r : 16 * r, 1. / 256);
    double low = lo - shear * r, hi = upM + shear * r + 2 * tilt * t;
    I st(ver == 1 ? 2. : 2.375, ver == 1 ? 1. : 2.);
    assert(st.x - st.r <= low && st.x + st.r >= hi);
    I g(t, t), H(3 * r, r);
    bool ok = cover(st, g, H);
    printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld "
           "depth %d\n",
           power, n, cells, proved, excluded, steps, depth);
    return !ok;
  }
  assert(n >= -2 && n <= 26 && power >= 2 && power <= 10);
  double r = ldexp(.5, -n), s = ldexp(.5, -power);
  if (n >= 25) {
    const double top = n == 25 ? .875 : .96875;
    lo = .75;
    shear = 0;
    ref = 0;
    double t = n == 25 ? 1. / 128 : 1. / 512;
    I p(t, t), z((lo + top + t) / 2, (top - lo + t) / 2);
    bool ok = cover(z, p, p);
    printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld "
           "depth %d\n",
           power, n, cells, proved, excluded, steps, depth);
    return !ok;
  }

  lo = 1 - 2 * s;
  ref = 3 * r;
  shear = n < 6 ? 0 : round(.68 * pow(ref, -.382)) - 1;
  assert(shear >= 0 && shear < 1024);
  double t = min(2 * r, .0625);
  I g(1 - s + .5 * t, s + shear * r + .5 * t);
  I p(t, t), h(3 * r, r);
  bool ok = cover(g, p, h);
  printf("power %d exponent %d cells %ld good %ld excluded %ld steps %ld depth "
         "%d\n",
         power, n, cells, proved, excluded, steps, depth);
  return !ok;
}
