// Local inequalities in D_NEXT.md using the MID_CONE interval primitives.
#define PC3461_MID_COMMON
#include "mid_cone.cpp"
namespace nextcut {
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
    I p = 1 - n, W(0, .45);
    if (n.l > 0)
      W = meet(W, I(0, .26001) / n);
    if (p.l > 0)
      W = meet(W, I(0, .18001) / p);
    I lu = sym(.30001), u(-.22001, 0), pp = meet(W * p, I(0, .18001));
    I ut = sym(2), l = sym(2), L, c, e, b, yb, z;
    I G(q(42).l, q(45).h), J(q(23).l, q(28).h);
    for (int j = 0; j < 5; j++) {
      L = L0 + h * lu;
      c = D / (L + 2);
      e = 2 * (L - 1) / (L + 2);
      b = c * n * y - e * k * p;
      yb = h * lu * n * y / (L + 2) + e * k * p;
      z = (h * pp * p + k * pp * b + W * sq(b)) / 3;
      I Tm = (1.1 * I(u.mag()) * ut.mag() + .2 * I(u.mag()) * l.mag() +
              q(170) * I(lu.mag()) * l.mag()) /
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
    stage = 6;
    if (F.mag() > (q(212, 1000) * n + q(31) * p).l ||
        l.mag() > (q(97) * n + q(22) * p).l)
      return false;
    stage = 1;
    if ((C * Om * X + B * (Y + sh * X)).mag() > (q(20) * sq(es)).l)
      return false;
    if (hyp(C, B) > (q(26) * es).l)
      return false;
    I dl[4], du[4], df[4], dz[4], cc[4], bb[4];
    I Tu = sym((1.1 * I(u.mag()) + .1 * lu.mag()).h),
      Tl = sym((.1 * I(u.mag()) + q(170) * lu.mag()).h);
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
                bb[1]) > q(44).l)
      return false;
    if (hyp(cc[2], bb[2]) > (q(36) * es).l ||
        hyp(cc[3], bb[3]) > (q(26) * es).l)
      return false;
    stage = 4;
    if (hyp(C - X * cc[0] - Y * cc[1], B - X * bb[0] - Y * bb[1]) >
        (q(22) * es).l)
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
} // namespace nextcut
void local() {
  assert(fegetround() == FE_TONEAREST);
  nextcut::Local l;
  for (int j = 0; j < 4; j++)
    for (int i = -16; i < 16; i++)
      assert(l.solve(I(0, 1), I(-1.101, 1.101), I(i / 16., (i + 1) / 16.), j));
  printf("PASS %ld checks %ld leaves\n", l.calls, l.passed);
}
namespace response {
constexpr int rate = 64, nt = rate * 8, center = nt + 1, msize = center * 2;
constexpr double dt = 1. / rate;
using Arr = array<double, msize>;
I pos(I x) { return I(max(0., x.l), max(0., x.h)); }
I cube(I x) { return x * sq(x); }
I fourth(I x) { return sq(sq(x)); }
// Taylor at zero. The remainder is bounded by .05^13/13! < tol.
I expminus(I z) {
  assert(z.h < .05 && z.l > 0);
  I t = 1;
  for (int j = 12; j >= 1; --j)
    t = 1 - z * t / j;
  return t + I(-tol, tol);
}
struct Bin {
  int index;
  bool possible;
  I beta, weight, vWeight, vLower, trans, d, A, p, W, wInt, h, R;
};
// A bin covers all times in one subinterval, or one infinite tail.
// Grid order is chronological. The index within a half is radial.
struct Grid {
  array<Bin, msize> data;
  I r = q(96), R = q(104), e, d, w, M, ps;
  Grid(int pm, int mm, int ew, int dw, int ww) {
    ps = q(pm);
    M = q(mm);
    e = q(ew, 1000);
    d = q(dw);
    w = q(ww, 1000);
    I x = 1, y = 1, X = expminus(dt * r), Y = expminus(dt * R), betaSum = 0;
    for (int j = 0; j <= nt; j++) {
      I beta = rt(2 * x / (1 + sq(x)));
      I bNext = rt(2 * x * X / (1 + sq(x * X)));
      I t = (1 - sq(y)) / (1 + sq(y)), t1 = (1 - sq(y * Y)) / (1 + sq(y * Y));
      I bInt = (j == nt ? q(210) : I(dt)) * beta;
      I vInt = bInt * cube(beta), vLower = j == nt ? I(0) : (t1 - t) / R;
      betaSum = betaSum + bInt;
      I d0 = q(1085, 1000);
      I E = d0 / (1 - q(115) * e * d0 * betaSum / 4);
      I A = q(115) * E * e * beta;
      I upper = j == nt ? 1 : t1;
      I a = q(40) * sq(d * e);
      I pp = ps;
      if (j != nt) {
        I inv = 2 * y * Y / (1 + sq(y * Y));
        if (inv.l > (a / ps).h)
          pp = a / inv;
      }
      I tp = q(35) * sq(d * e * beta);
      I qri = j == nt ? I(0) : cube(bNext / beta);
      double cutoff = ww > 40 ? 3.375 : (ww > 35 ? 3.625 : 3.75);
      if (j * dt == cutoff)
        assert((2 * y / (1 + sq(y))).l > w.h);
      for (int sign : {-1, 1}) {
        int k = sign == -1 ? nt - j : center + j;
        I p = sign == -1 ? pp : tp;
        I wi = q(115) * E * e * bInt + p * (j == nt ? q(210) : I(dt));
        if (j == nt && sign == -1)
          wi = q(115) * E * e * bInt + M;
        I base = sign == -1 ? (1 - upper - sq(w)) / R : (1 + t - sq(w)) / R;
        data[k] = {j,         sign == -1 && (j + 1) * dt >= cutoff,
                   beta,      bInt,
                   vInt,      vLower,
                   qri,       E,
                   A,         p,
                   A + p,     wi,
                   pos(base), R * upper};
        assert((q(212, 1000) * A + q(31) * p).h < q(78, 1000).l);
      }
      x = x * X;
      y = y * Y;
    }
  }
};
// Caps proposed numerically are accepted only by the subsequent strict test.
struct Caps {
  Arr n{}, j{}, v{};
  void widen() {
    for (Arr *a : {&n, &j, &v})
      for (double &s : *a)
        s = s * 1.015 + 1.e-7;
  }
};
struct Cost {
  I lead, x, theta, error, boundary, J, Imax, initial;
  void verify() {
    I sum = x + theta + error + boundary + 2 * J + initial;
    printf("lead %.8g x %.8g theta %.8g err %.8g boundary %.8g 2J %.8g initial "
           "%.8g margin %.8g\n",
           lead.l, x.h, theta.h, error.h, boundary.h, (2 * J).h, initial.h,
           (lead - sum).l);
    assert((lead - sum).l > q(12).h);
  }
};
Caps apply(const Grid &grid, const Caps &c, bool test) {
  Caps z;
  Arr f{}, g{}, imp{};
  auto &bins = grid.data;
  I e = grid.e, d = grid.d, w = grid.w;
  double imax = 0;
  for (int i = 0; i < center; i++)
    if (bins[i].possible)
      imax = max(imax, c.j[i]);
  I y0 = cube(rt(w)) + imax, yi = rt(w) * y0,
    ni = (q(128) * 12 + q(19)) * d * yi;
  I hmax = 0, jmax = 0, pl = 0;
  Cost cost;
  for (int i = 0; i < msize; i++) {
    const auto &b = bins[i];
    I j = c.j[i], n = c.n[i], v = c.v[i], B = b.beta, E = b.d, W = b.W, p = b.p;
    I u = cube(B) + j, l = b.weight;
    hmax = hmax + l * u;
    jmax = jmax + l * j;
    I bu = q(115) * e * (n + E * hmax / 2);
    I ff = q(22) * bu + q(31) * v + (q(31) * p + q(35, 1000) * b.A) * u;
    I gg = p * u + W * (q(66) * bu + q(25) * v + q(15) * W * u);
    I dc = q(44) * b.wInt * n +
           E * (l * (q(36) * v + q(26) * W * u) + q(11) * b.wInt * hmax);
    f[i] = ff.h;
    g[i] = gg.h;
    imp[i] = (q(1875, 10000) * E * l * (b.R * u + ff) + dc).h;
    if (test) {
      assert(f[i] >= 0 && g[i] >= 0 && imp[i] >= 0);
      I V = b.vWeight, H = b.h - jmax;
      cost.lead =
          cost.lead + 2 * (b.vLower * pos(H) * (1 - q(22, 1000) * W) / sq(E) -
                           V * pos(-H) * q(110) * sq(E));
      cost.x = cost.x + 2 * q(110) * E * n * V;
      cost.theta =
          cost.theta + q(69, 1000) * sq(E) * (3 * b.R * u + ff) * B * V;
      cost.error =
          cost.error +
          q(40) * (E * dc * fourth(B) + q(26) * W * E * (n + 2 * E * hmax) * V);
      cost.Imax = cost.Imax + (q(110) + q(11) * W) * sq(E) * V / 2;
      I dl = B * (q(107) * bu + q(27) * v + q(29) * W * u);
      assert(dl.h < 1);
      pl = pl + l * v;
      I db = q(105) * (q(8) * dl + q(5) * q(41) * yi + q(53, 1000) * pl +
                       q(4, 1000) * grid.M);
      I b1 = q(105) * (q(8) * (q(97) * b.A + q(22) * p) + q(5) * q(55, 1000) +
                       q(53, 1000) * grid.M);
      cost.J =
          cost.J + V * (db * sq(q(103) * E) +
                        2 * b1 *
                            (hmax * sq(q(103) * E) +
                             q(103) * E * (q(103) * n + q(19) * E * B * u)));
    }
  }
  for (int sign : {-1, 1}) {
    auto index = [sign](int j) { return sign == -1 ? nt - j : center + j; };
    // Radial derivative error propagates outward from time zero.
    I J = 0;
    for (int j = 0; j <= nt; j++) {
      int i = index(j);
      if (j == nt)
        z.j[i] = max(J.h, (q(71) * f[i]).h);
      else {
        z.j[i] = (J + I(dt) * f[i]).h;
        J = J * bins[i].trans + I(dt) * f[i];
      }
    }
    // The slope variation propagates inward from i or infinity.
    I P = 0;
    for (int j = nt; j >= 0; j--) {
      int i = index(j);
      double enter = bins[i].possible ? (3 * grid.ps * y0).h : 0.;
      if (j == nt)
        P = max(enter, (q(71) * g[i]).h);
      else {
        z.v[i] = (I(max(enter, P.h)) + I(dt) * g[i]).h;
        P = I(max(enter, (P * bins[i].trans).h)) + I(dt) * g[i];
      }
      if (j == nt)
        z.v[i] = P.h;
    }
    // The sheared angular perturbation propagates forward in time.
    I N = sign == -1 ? ni : I(c.n[nt]);
    for (int i = sign == -1 ? 0 : center; i < (sign == -1 ? center : msize);
         i++) {
      N = N + imp[i];
      z.n[i] = (q(107) * N).h;
    }
  }
  if (test) {
    for (int i = 0; i < msize; i++)
      assert(z.n[i] < c.n[i] && z.j[i] < c.j[i] && z.v[i] < c.v[i]);
    cost.Imax = cost.Imax + q(10) * sq(w * d);
    cost.initial = 6 * yi * q(105) * cost.Imax;
    cost.boundary = q(40) * sq(w) * d * ni;
    cost.verify();
  }
  return z;
}
void run() {
  Grid grid(18, 22, 140, 128, 52);
  I lo = 0, hi = 0;
  for (auto b : grid.data) {
    lo = lo + b.vLower * (1 - q(132, 1000) * b.W) / (2 * sq(b.d));
    hi = hi + b.vWeight * (q(110) + q(11) * b.W) * sq(b.d) / 2;
  }
  lo = lo - sq(grid.w) * (q(50) + q(10) * sq(grid.d));
  hi = hi + q(10) * sq(grid.w * grid.d);
  printf("I=[%g,%g]\n", lo.l, hi.h);
  assert(lo.l > q(75).h && hi.h < q(147).l);
  for (auto grid : {Grid(12, 15, 120, 124, 40), Grid(18, 22, 120, 124, 34)}) {
    Caps c;
    for (int i = 0; i < 30; i++)
      c = apply(grid, c, false);
    c.widen();
    apply(grid, c, true);
  }
}
} // namespace response
int main() {
  local();
  response::run();
}
