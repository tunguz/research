// PC-3461. The reverse barrier and differential comparison of ALL_CONE.md.
#define PC3461_MID_COMMON
#include "mid_cone.cpp"

// Separated Taylor expansions in M and E, with exact remainders.
struct Coeff {
  I b0, b1, b2, b3, F;
  Coeff(const Param &k, I M, I E) {
    for (int i = 0; i < 4; i++) {
      I c = k.c[i], f = k.f[i], w = k.v[i], u = -c * k.z * M;
      Remainder r(u), t(k.z * f * E);
      b0 = b0 + w * sq(c) * r.two;
      b1 = b1 + k.z * w * f * sq(c) * r.two;
      I wt = w * sq(f) * (1 + u * r.one);
      b2 = b2 + wt * t.two;
      b3 = b3 + k.z * wt * f * (.5 * t.three - .25 * t.two);
      F = F + .5 * k.z * w * c *
                  (sq(c * M) * r.two - c * f * M * E * r.one +
                   (1 + u * r.one) * t.two * sq(f) * sq(E));
    }
    F = F + 1 - .5 * k.eta * M;
  }
};
struct Bound {
  I dmax, A, B, R0;
  long calls = 0;
  bool ok(array<I, 4> box) {
    auto [d, N, R, x] = box;
    Param k(d);
    I z = k.z;
    I X = .75 * z * sq(x), a = 1 + X, M = N * a, E = rt(N) * x;
    I f = rt(A - B * N);
    if (M.l > 11 || E.l > 2.8 || E.h < -2.8)
      return true;
    if ((z * E).mag() > .25)
      return false;
    Coeff c(k, M, E);
    I Dn = -2 * a + a * M * (c.b0 + c.b1 * E) + sq(x) * c.b2;
    if ((Dn + sq(R) * X - 2 * R * f).l > 0 || (Dn.l > 0 && R.h <= 0))
      return true;
    I t1 = A - 1 + N * (sq(a) * (.5 * c.b0 + .25 * c.b1 * E) - 1.5 * B) +
           sq(x) * E * c.b3 + X * (c.F - sq(R) - 1);
    I fp0 = A - 1.5 * B * N;
    if (R.l >= 0 && fp0.h <= 0)
      return t1.l > 0;
    if (f.l <= .06)
      return false;
    I t = t1 - X * R * fp0 / f;
    return t.l > 0;
  }
  bool run(array<I, 4> box, int l = 0) {
    calls++;
    if (ok(box))
      return true;
    if (l > 54 || calls > 5000000) {
      printf("FAIL barrier calls %ld", calls);
      for (auto a : box)
        printf(" [%g,%g]", a.l, a.h);
      puts("");
      return false;
    }
    double scale[] = {10, .6, 1, 3}, w = 0;
    int j = 0;
    for (int i = 0; i < 4; i++)
      if (double a = scale[i] * (box[i].h - box[i].l); a > w) {
        w = a;
        j = i;
      }
    auto other = box;
    box[j].h = other[j].l = (box[j].h + box[j].l) / 2;
    return run(box, l + 1) && run(other, l + 1);
  }
};

void verify_polynomial() {
  for (int i = 0; i < 24; i++)
    for (int j = 0; j < 80; j++)
      for (int h = -64; h < 64; h++) {
        Param k(.078125 + (.25 - .078125) * (I(i, i + 1) / 24));
        I M = 10 * (I(j, j + 1) / 80),
          E = q(190) * (I(h, h + 1) / 64) / rt(k.d);
        Coeff c(k, M, E);
        I a0 = c.b0 + c.b1 * E - q(31), b0 = c.b2 - 7;
        I a1 = .5 * c.b0 + .25 * c.b1 * E - q(15);
        I b1 = (c.b3 - 4.5 * k.z) * I(min(E.l, 0.), min(E.h, 0.));
        assert((c.F + q(15) * M).h < q(135).l);
        assert(b0.l > 0 && (a0.l > 0 || (a0 * sq(M) + b0 * sq(E)).l > 0));
        if (!(c.b3.l > 0 && (c.b3 - 4.5 * k.z).h < 0 &&
              (a1.l > 0 || (a1 * sq(M) + b1 * sq(E)).l > 0))) {
          printf("FAIL d %g M %g E %g b3 %g a1 %g d1 %g\n", k.d.l, M.l, E.l,
                 (c.b3 - 4.5 * k.z).h, a1.l, (a1 * sq(M) + b1 * sq(E)).l);
          exit(1);
        }
      }
  puts("PASS polynomial");
}

struct Reverse {
  double mmax = 0, ymax = 0, pmax = 0, emax = 0;
  bool run(I d, I A, I B, I N) {
    I L = q(31), K = q(15), inv1 = q(135);
    auto ra = [](I l) { return I(max(0., l.h)); };
    auto pos = [](I x) { return I(max(0., x.l), max(0., x.h)); };
    auto hump = [&](I b) {
      return 1 / (4 * b) - b * sq(pos(I(N.l) - 1 / (2 * b)));
    };
    I D0 = 2 * hump(.5 * L), Y0 = N * rt(A - B * N);
    I M = N.h + .75 * sq(d) * pos(4 * Y0 + D0) / 7;
    I Y = Y0.h;
    constexpr int steps = 512;
    I step = (.5 - .5 * d) / steps;
    for (int i = 0; i < steps; i++) {
      I t = .5 - I(i, i + 1) * step;
      I r = d / t;
      I u = 1 - (inv1 - K * N) * sq(t);
      assert(u.l > 0);
      I guess = Y + .20;
      I W = 2 * guess / t + D0;
      if (W.h < 0)
        return true;
      I E2 = ra(pos(W) / (7 + .75 * sq(r)));
      I p = guess + q(164, 1000) * d * pos(W);
      I y = Y + step * (pos(hump(K) + q(450) * sq(d) * E2 * rt(E2)) / u +
                        .75 * sq(r) * E2);
      if (y.h >= guess.l) {
        printf("guess fail %g %g %g\n", d.h, y.h, guess.l);
        return false;
      }
      Y = y.h;
      M = (M + step * p / u).h;
      mmax = max(mmax, M.h);
      ymax = max(ymax, Y.h);
      pmax = max(pmax, p.h);
      emax = max(emax, rt(E2 * d).h);
    }
    return true;
  }
};

int main() {
  assert(fegetround() == FE_TONEAREST);
  verify_polynomial();
  I A = q(128), B = q(145, 1000);
  Bound b{.25, A, B, 2};
  if (!b.run({I(.078125, b.dmax.h), I(0, (A / B).h), I(-1, b.R0.h), I(-2, 2)}))
    return 1;
  printf("PASS barrier, %ld cells\n", b.calls);
  Reverse a;
  for (int i = 0; i < 96; i++)
    for (int j = 0; j < 128; j++) {
      I d = .078125 + (.25 - .078125) * (I(i, i + 1) / 96),
        N = (A / B) * (I(j, j + 1) / 128);
      if (!a.run(d, A, B, N))
        return 1;
    }
  assert(a.mmax < q(979).l && a.ymax < 8 && a.pmax < 14 && a.emax < q(185).l);
  printf("PASS enclosure M %g, Y %g, p %g, E sqrt(d) %g\n", a.mmax, a.ymax,
         a.pmax, a.emax);
}
