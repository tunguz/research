// PC-3461. A transverse direction on the upper angular strip.
// See ALL_CONE.md for the hypotheses, formulas and replay.
#define PC3461_MID_COMMON
#include "mid_cone.cpp"

// Write D as a Taylor polynomial in E with exact second-order remainder.
struct Baseline {
  I d0, d1;
  array<I, 4> weight;
  Baseline(const Param &k, I M) {
    for (int i = 0; i < 4; i++) {
      I c = k.c[i], f = k.f[i], w = k.v[i], u = -c * k.z * M;
      Remainder r(u);
      d0 = d0 + w * sq(c) * r.two;
      d1 = d1 + k.z * w * f * sq(c) * r.two;
      weight[i] = w * sq(f) * (1 + u * r.one);
    }
  }
  I d2(const Param &k, I E) const {
    I total;
    for (int i = 0; i < 4; i++)
      total = total + weight[i] * Remainder(k.z * k.f[i] * E).two;
    return total;
  }
};

void state_test(int dv) {
  for (int l = 0; l < 8; l++) {
    Param k(I(q(dv * l, 800).l, q(dv * (l + 1), 800).h));
    assert(sq(k.O).l > q(308).h);
    assert((.75 * k.d / k.O).h < q(14).l);
    for (int i = 0; i < 16; i++) {
      I M(i / 8., (i + 1) / 8.);
      Baseline b(k, M);
      if (!(b.d0.l > .28 && b.d1.mag() < .16)) {
        printf("b fail %.5f %.5f\n", b.d0.l, b.d1.mag());
        exit(1);
      }
      for (int j = -48; j < 48; j++) {
        I E(j / 32., (j + 1) / 32.);
        Data D(k, 1, M, E);
        if (!(D.F.h < 1.21 && D.A.l > .20 &&
              (b.d2(k, E) - q(230) * sq(k.O)).l > 0)) {
          printf("fail d %.2f M%.4f E%.4f F%.4f A%.4f b%.4f\n", k.d.h,
                 M.h, E.l, D.F.h, D.A.l, (b.d2(k, E) / sq(k.O)).l);
          exit(1);
        }
      }
    }
  }
  puts("PASS state domain");
}
struct Audit {
  I K, C, aa, bb, g, dmax, Mmax;
  int stage = 0, turn = 0;
  long calls = 0, leaves = 0;
  bool ok(array<I, 5> box) {
    auto [R, s, w, ang, d] = box;
    Param k(d);
    I z = k.z, O = k.O, M = sq(s), u = k.eta / 6;
    Baseline base(k, M);
    Circle dir(ang, turn);
    I X = dir.x / O, J = dir.y, theta = 1.5 * d * X * (J + .5 * d * R * X);
    I f = rt(1 - u * M), L = (1 - 1.5 * u * M) / f,
      b = u * (1.5 - 1 / (1 + f)) / f, Lx = (1.5 * u - .5 * u * L / f) / f;
    // Normalize angular radius by sqrt(M) and intersect the energy identity.
    I t(0, 1.7);
    stage = 1;
    for (int i = 0; i < 3; i++) {
      I E = t * X * s;
      I den = 3 + 2 * R * (theta + .75 * z * L * sq(X)) +
              sq(X) * (base.d2(k, E) - 3 * sq(O));
      if (den.l <= .5)
        return false;
      I v = (2 + 2 * R * (f + z * w) - M * base.d0 - s * M * base.d1 * t * X) /
            den;
      if (v.h < 0)
        return true;
      I t1 = rt(v);
      double a = max(t.l, t1.l), b = min(t.h, t1.h);
      if (a > b)
        return true;
      t = I(a, b);
    }
    I x = t * X, y = t * J, yt = y + .5 * d * R * x, E = s * x;
    I j = f + z * (w - .75 * L * sq(x)), qq = j - sq(t) * theta;
    if (qq.l <= .2 || j.l <= .4)
      return false;
    Data h(k, s, 1, x);
    I F = h.F, A = h.A, B = h.B, VE = 3 * d * h.Bs, Rp = F - sq(R),
      H = rt(sq(O) - .25 * z * sq(R));
    I dot, F1, Vx, Lx0;
    for (int i = 0; i < 4; i++) {
      I c = k.c[i], ff = k.f[i], r = ff * x - c * s, v = k.v[i];
      Remainder phi(z * s * r);
      dot = dot + v * sq(r) * (.5 * r * phi.three - .25 * x * ff * phi.two);
      F1 = F1 + v * sq(r) * c * phi.two;
      Vx = Vx + v * sq(r) * ff * phi.two;
      Lx0 = Lx0 + .25 * v * ff * r * (r * phi.two - x * ff * phi.one);
    }
    // Barriers for (Y/M - f + .75 z L x^2)/z use w = +-g.
    stage = 2;
    if (w.l <= -g.l || w.h >= g.l) {
      I v = s * dot + .75 * (Rp - L * (R + L) + Lx * M * qq) * sq(x) +
            (L + qq) * w;
      if ((w.l <= -g.l && v.h >= 0) || (w.h >= g.l && v.l <= 0))
        return false;
    }
    I V = sq(H);
    I kap = s * (.5 * d * E * A - B);
    I D11 = -z * R * Rp / (4 * V),
      D12 = (.5 * d * Rp - h.C + .5 * d * E * s * VE - 1.5 * z * x * kap) / H;
    // Coefficients of the normalized derivative P of delta Y + L delta X.
    I At = aa - bb * s;
    I pk = .5 * z * F1 - 1.5 * d * x * h.Bs + .75 * z * sq(x) * A +
           Lx * (z * (w - .75 * L * sq(x)) - sq(t) * theta);
    I pt = -.75 * z * (2 * R + L) * sq(X) / j;
    I px = (Lx0 +
            1.5 * s * x * (R * b + 1.5 * d * x * h.Bs - .75 * z * sq(x) * A) +
            .75 * s * sq(x) * VE) *
           z / H;
    I pg = -1.5 * z * x * R / H;
    I Px = s * px + (1 + R) * pg, PK = M * pk, PT = sq(t) * pt;
    I pmin = L - K * PK.mag() - At * PT.mag() - C * Px.mag();
    stage = 3;
    if (pmin.l <= .10 || At.l <= 0)
      return false;
    stage = 4;
    for (int i : {-1, 1})
      if ((K * (2 * L + i * PK * K) - i -
           At * (K * PT + i * .75 * z * sq(x) / j).mag() -
           C * (K * Px + i * 1.5 * z * R * x / H).mag())
              .l <= 0)
        return false;
    // The radial boundary sign is tested after extracting its three
    // nonnegative weights 1+R, t^2 and s. This includes the corner at D.
    I T0 = 1.5 + .75 * z * (2 * sq(R) - F) * sq(X) + 1.5 * d * R * X * J;
    I c1 = At * (1 - C * pg.mag());
    I c2 = At * (T0 / j - At * pt.mag());
    I c3 = .5 * bb * qq - s * At * b + At * (.25 * z * x * Vx / j) -
           s * K * (j * A + At * pk.mag()) -
           C * (At * px.mag() + s * (j * (VE - 1.5 * z * x * A) / H).mag());
    stage = 5;
    if (min({c1.l, c2.l, c3.l}) <= 0 &&
        ((1 + R) * c1 + sq(t) * c2 + s * c3).l <= 0)
      return false;
    // The angular derivative is a quadratic on a circle.
    stage = 6;
    for (int i : {-1, 1})
      for (int h : {-1, 1}) {
        I T = i * At, K0 = h * K;
        if (!quadratic(L + PK * K0 + PT * T + .5 * (R + qq),
                       C * Px + .5 * H * x * T / (j * C),
                       (.5 * (yt + d * R * x) * T / j - kap * K0) / C, -D11,
                       -D12, 0, 16))
          return false;
      }
    return true;
  }
  bool cover(array<I, 5> box, int level = 0) {
    ++calls;
    if (ok(box)) {
      ++leaves;
      return true;
    }
    if (level > 60 || calls > 3000000) {
      printf("FAIL stage %d turn%d cells %ld\n", stage, turn, calls);
      for (I z : box)
        printf(" [%g,%g]", z.l, z.h);
      puts("");
      return false;
    }
    double scale[] = {2, 3, 1, 3, 5};
    int k = 0;
    double w = 0;
    for (int i = 0; i < 5; i++) {
      double t = scale[i] * (box[i].h - box[i].l);
      if (t > w) {
        w = t;
        k = i;
      }
    }
    auto other = box;
    double mid = (box[k].l + box[k].h) / 2;
    box[k].h = mid;
    other[k].l = mid;
    return cover(box, level + 1) && cover(other, level + 1);
  }
  bool run() {
    for (turn = 0; turn < 4; turn++)
      for (int i = -8; i < 8; i++)
        if (!cover({I(-1, q(120).h), I(0, rt(Mmax).h), I(-g.h, g.h),
                    I(i / 8., (i + 1) / 8.), I(0, dmax.h)}))
          return false;
    printf("PASS d %.3f with %ld leaves %ld cells\n", dmax.h, leaves, calls);
    return true;
  }
};

int main() {
  assert(fegetround() == FE_TONEAREST);
  state_test(30);
  constexpr int rows[][7] = {{850, 1950, 2510, 1490, 190, 8, 200},
                             {500, 1330, 1800, 1050, 190, 10, 200},
                             {450, 1040, 1390, 823, 190, 11, 200},
                             {380, 1000, 1350, 820, 190, 12, 200},
                             {300, 720, 990, 601, 190, 13, 200},
                             {250, 580, 780, 470, 190, 15, 200},
                             {205, 440, 640, 385, 190, 17, 200},
                             {175, 340, 520, 305, 190, 19, 200},
                             {150, 285, 465, 265, 190, 20, 200},
                             {130, 240, 411, 251, 190, 21, 200},
                             {114, 200, 370, 220, 165, 25, 200},
                             {135, 200, 390, 225, 190, 25, 150},
                             {118, 175, 340, 200, 170, 28, 150},
                             {119, 172, 310, 181, 168, 30, 120}};
  for (auto &row : rows) {
    auto [K, C, a, b, g, d, M] = row;
    Audit test{q(K), q(C), q(a), q(b), q(g), q(d), q(M)};
    if (!test.run())
      return 1;
  }
}
