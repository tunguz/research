// Local inequalities in D_ENLARGED.md using the MID_CONE interval primitives.
#define PC3461_MID_COMMON
#include "mid_cone.cpp"
namespace enlarge {
I sym(double s) { return I(-s, s); }
I meet(I a, I b) { return I(max(a.l, b.l), min(a.h, b.h)); }
double maxnorm(I a, I b, I c, I d) {
  I t = sq(a) + sq(c), u = sq(b) + sq(d), v = a * b + c * d;
  return rt((t + u + hyp(t - u, 2 * v)) / 2).h;
}
struct Local {
  int stage = 0;
  long calls = 0, passed = 0;
  bool check(I n, I R, I t, int quadrant) {
    I m(447. / 1024, 449. / 1024);
    I k = rt((3 * m - 1) / 2), h = sq(k), sigma = rt(3 - 4 * m),
      rho = sigma / k;
    I L0 = 2 - 2 * m, D = L0 + 2;
    Circle unit(t, quadrant);
    I X = unit.x, Y = unit.y, y = Y / sigma;
    // n=A/(A+p), p is now normalized. Lower-case l, ut, b and z
    // are divided by W, with pp and lu their unscaled p and l.
    I p = 1 - n, W(0, .146);
    if (n.l > 0)
      W = meet(W, I(0, .13001) / n);
    if (p.l > 0)
      W = meet(W, I(0, .01501) / p);
    I lu = sym(.125), u(-.00701, 0), pp = meet(W * p, I(0, .01501));
    I ut = sym(2), l = sym(2), L, c, e, b, yb, z;
    I G(q(431, 1000).l, q(443, 1000).h), J(q(24).l, q(264, 1000).h);
    for (int j = 0; j < 5; j++) {
      L = L0 + h * lu;
      c = D / (L + 2);
      e = 2 * (L - 1) / (L + 2);
      b = c * n * y - e * k * p;
      yb = h * lu * n * y / (L + 2) + e * k * p;
      z = (h * pp * p + k * pp * b + W * sq(b)) / 3;
      I Tm = (1.1 * I(u.mag()) * ut.mag() + .2 * I(u.mag()) * l.mag() +
              1.6 * I(lu.mag()) * l.mag()) /
             2;
      ut = meet(ut, R * p - z / 2 - I(0, Tm.h) / 4);
      u = meet(u, W * ut);
      l = meet(l, (n * X + k * h * pp * b + 2 * k * R * yb - J * ut / 2) /
                      (1 + J / (2 * L)));
      lu = meet(lu, W * l);
    }
    I Lall = I(min(L.l, L0.l), max(L.h, L0.h));
    I F = G / 2 * (ut - l / Lall);
    I g = -k * l * (X + 2 * k * R * y) / D - k * (k * p - b) * y / 3;
    I f = -2 * k * (F * y + R * g);
    I sh = R / (2 * rho), Om = rt(1 - (.5 - sq(R) / 4) / sq(rho));
    I C = Om * f, B = sigma * g + sh * f;
    I es = rt(1 + (sq(sh) + sq(Om) - 1) * sq(X) + 2 * sh * X * Y);
    stage = 1;
    if (hyp(C, B) > (q(28) * es).l)
      return false;
    I dl[4], du[4], df[4], dz[4], cc[4], bb[4];
    I Tu = sym((1.1 * I(u.mag()) + .1 * lu.mag()).h),
      Tl = sym((.1 * I(u.mag()) + 1.6 * lu.mag()).h);
    // Two free oscillator variations, one p variation and one R
    // variation holding the sheared coordinates fixed.
    for (int j = 0; j < 4; j++) {
      I r = j == 3 ? 1. : 0., v = j == 2 ? 1. : 0.;
      I dx = j == 0 ? 1. : 0.,
        dy = (j == 1 ? I(1.) : (j == 3 ? -X / (2 * rho) : I(0))) / sigma;
      I dx0 = j == 3 ? dx * n : dx, dy0 = j == 3 ? dy * n : dy;
      I db = c * dy0 - e * k * v;
      I db_l = -h * W * (b + 2 * k * p) / (L + 2);
      I diff = h * lu * dy0 / (L + 2) + e * k * v;
      I dz0 = ((2 * h * p + k * b) * v + (k * p + 2 * b) * db) / 3;
      I dz_l = (k * p + 2 * b) * db_l / 3;
      I first =
          dx0 + k * h * (W * v * b + pp * db) + 2 * k * (r * yb + R * diff);
      I den = 1 + J / (2 * L) + (2 * k * R - k * h * pp) * db_l;
      I U = (4 * (p * r + R * v) - 2 * W * dz0) / (4 + Tu),
        U_l = -(Tl + 2 * W * dz_l) / (4 + Tu);
      dl[j] = (first - J * U / 2) / (den + J * U_l / 2);
      du[j] = U + U_l * dl[j];
      df[j] = G / 2 * (du[j] - dl[j] / L);
      dz[j] = dz0 + dz_l * dl[j];
      db = db + db_l * dl[j];
      I scale = j < 2 ? n : I(1.);
      I dg = -k *
                 (scale * dl[j] * (X + 2 * k * R * y) +
                  l * (dx + 2 * k * (r * y + R * dy))) /
                 D -
             k * (scale * (k * v - db) * y + (k * p - b) * dy) / 3;
      I ff = -2 * k * (scale * df[j] * y + F * dy + r * g + R * dg);
      cc[j] = Om * ff;
      bb[j] = sigma * dg + sh * ff + r * f / (2 * rho);
    }
    stage = 2;
    if (hyp(df[0], df[1]) > q(22).l || df[2].mag() > q(31).l ||
        df[3].mag() > (q(31) * p + q(35, 1000) * n).l)
      return false;
    if (hyp(dl[0], dl[1]) > q(107).l || dl[2].mag() > q(27).l ||
        dl[3].mag() > q(29).l)
      return false;
    if (hyp(dz[0], dz[1]) > q(66).l || dz[2].mag() > q(25).l ||
        dz[3].mag() > q(15).l)
      return false;
    stage = 3;
    if (maxnorm((cc[0] - sh * cc[1]) / Om, cc[1], (bb[0] - sh * bb[1]) / Om,
                bb[1]) > q(48).l)
      return false;
    if (hyp(cc[2], bb[2]) > (q(36) * es).l ||
        hyp(cc[3], bb[3]) > (q(28) * es).l)
      return false;
    stage = 4;
    if (hyp(C - X * cc[0] - Y * cc[1], B - X * bb[0] - Y * bb[1]) >
        (q(24) * es).l)
      return false;
    return true;
  }
  bool solve(I n, I R, I t, int j, int depth = 0) {
    ++calls;
    if (check(n, R, t, j)) {
      ++passed;
      return true;
    }
    if (calls > 3000000 || depth > 35) {
      fprintf(stderr, "fail stage %d, n%g R%g t%g j%d\n", stage, n.l, R.l, t.l,
              j);
      return false;
    }
    I a[3] = {n, R, t};
    int best = 0;
    double v = 0;
    for (int i = 0; i < 3; i++) {
      double u = (a[i].h - a[i].l) * (i == 0 ? 1. : i == 1 ? .7 : 2.5);
      if (u > v) {
        best = i;
        v = u;
      }
    }
    double x = (a[best].l + a[best].h) / 2;
    a[best].h = x;
    if (!solve(a[0], a[1], a[2], j, depth + 1))
      return false;
    a[best] = I(x, best == 0 ? n.h : best == 1 ? R.h : t.h);
    return solve(a[0], a[1], a[2], j, depth + 1);
  }
};
} // namespace enlarge
int main() {
  assert(fegetround() == FE_TONEAREST);
  enlarge::Local l;
  for (int j = 0; j < 4; j++)
    for (int i = -16; i < 16; i++)
      assert(l.solve(I(0, 1), I(-1.071, 1.071), I(i / 16., (i + 1) / 16.), j));
  printf("PASS %ld checks %ld leaves\n", l.calls, l.passed);
}
