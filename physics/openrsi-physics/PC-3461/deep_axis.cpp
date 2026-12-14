// The independent variables are P (possibly sheared), g and D.
// Reuse the degree-two models, including all three tangent weights.
struct Ring {
  const Box &u;
  T point(I x) const {
    T w{};
    w.x = x.x;
    w.r = x.r;
    w.bounds(u);
    return w;
  }
  T plus(const T &x, const T &y, double b = 1.) const {
    Acc v;
    v.add(1., x);
    v.add(b, y);
    return v.finish(1., u);
  }
  T mul(const T &x, const T &y) const {
    Acc v;
    v.prod(x, y);
    return v.finish(1., u);
  }
  T scale(const T &x, double a) const {
    Acc v;
    v.add(a, x);
    return v.finish(1., u);
  }
  T pow(const T &v, double k = -1.) const {
    auto f = [&](I x) { return k == -1. ? inv(x) : root(x); };
    I c = v.x, lo = I(v.x, v.yr).lo();
    if (lo.x <= 0)
      throw Bad{};
    I A = f(c), B = A * k / c, C = B * ((k - 1) * .5) / c;
    T d = v;
    d.x = 0;
    d.bounds(u);
    T r = plus(point(A), mul(d, plus(point(B), mul(d, point(C)))));
    double e = (f(lo) * k * (k - 1) * (k - 2) / (6 * lo * lo * lo)).mag() *
               v.yr * v.yr;
    r.r = wide(r.r + e * v.yr);
    r.d = wide(r.d + 3 * e * v.yd);
    r.bounds(u);
    return r;
  }
  void grow(T &x, double r) const {
    x.r = wide(x.r + r);
    x.d = wide(x.d + 4096 * r);
    x.bounds(u);
  }
};
Box start(Input in, I t, int N, double x, Shear sh) {
  I P0 = sh.eval(in), G0 = in.L, D0 = in.J;
  auto bisect = [&](bool lower) {
    double l = 0, r = .5;
    for (int i = 0; i < 20; i++) {
      double y = (l + r) * .5;
      I q = y;
      I f = 2 * (1 - q) * (G0 * G0 * P0 - q * q * q) * G0 - D0 * q * q * q;
      if (lower ? f.lo() > 0 : f.hi() > 0)
        l = y;
      else
        r = y;
    }
    return lower ? l : r;
  };
  double a = bisect(true), b = bisect(false);
  I h((a + b) * .5, (b - a) * .5);
  I T0 = 1 / (1 + D0 / (2 * G0 * (1 - h)));
  I chi = (2 - T0) / (3 + h * (1 - T0) / (1 - h));
  I S = chi - logarithm(h / G0) / logarithm(t);
  Box u{};
  u.slope = {P0 * (1 - 2 * S) - sh.a * G0 * S - sh.b * D0 * (S - 1), G0 * S,
             D0 * (S - 1)};
  u.w = {u.slope[0].mag(), u.slope[1].mag(), u.slope[2].mag()};
  u.h = {in.G.r, in.L.r, in.J.r};
  for (int j = 0; j < 3; j++)
    if (u.w[j] > 1.e8 || u.h[j] > 2)
      throw Bad{};
  for (int j = 0; j < 6; j++) {
    int l = ii[j], k = jj[j];
    u.h[j + 3] = up(u.h[l] * u.h[k]);
    u.w[j + 3] = up(u.h[l] * u.w[k] + u.h[k] * u.w[l]);
  }
  Ring R{u};
  T one = R.point(1), P = R.point(sh.center(in)), D = R.point(D0.x),
    G = R.point(G0.x);
  P.a[0] = G.a[1] = D.a[2] = 1;
  P.a[1] = sh.a;
  P.a[2] = sh.b;
  P.bounds(u);
  D.bounds(u);
  G.bounds(u);
  T g[36]{}, q[36]{}, y[36]{}, w[36]{};
  assert(N >= 12 && N <= 30);
  T z = R.plus(one, G, -1);
  g[0] = G;
  g[1] = R.scale(R.plus(P, R.mul(G, z), -2), x);
  y[0] = R.plus(D, R.mul(z, R.plus(P, G, -1)), -2);
  q[0] = one;
  q[1] = R.scale(R.plus(R.scale(G, 3), one, -1), x);
  for (int n = 0; n <= N; n++) {
    if (n) {
      Acc v;
      for (int j = 0; j < n; j++)
        v.prod(g[j], w[n - 1 - j]);
      y[n] = v.finish(x / n, u);
    }
    g[n + 2] = R.scale(y[n], x * x / ((n + 1) * (n + 2)));
    q[n + 2] = R.scale(g[n + 1], 6 * x / ((n + 2) * (n + 3)));
    Acc v;
    v.add(-10., y[n]);
    for (int j = 1; j <= n; j++)
      v.add(-(n + 3 + 2 * j), R.mul(q[j], w[n - j]));
    w[n] = v.finish(1. / (n + 3), u);
  }
  q[N + 3] = R.scale(g[N + 2], 6 * x / ((N + 3) * (N + 4)));
  Acc gs, ds, qs, rs, ys, ws;
  for (int n = 0; n <= N + 3; n++) {
    if (n <= N) {
      ys.add(1., y[n]);
      ws.add(1., w[n]);
    }
    if (n <= N + 2) {
      gs.add(1., g[n]);
      ds.add(n, g[n]);
    }
    qs.add(1., q[n]);
    rs.add(n + 1, q[n]);
  }
  auto wt = [](const T &v) { return wide(v.z + v.yd / 4096); };
  double A = 1., Qsum = 0, Gsum = 0, Wsum = 0, Rem1 = 0, Rem2 = 0;
  for (int j = 0; j <= N + 2; j++)
    Gsum += wt(g[j]);
  for (int j = 1; j <= N + 3; j++)
    Qsum += wt(q[j]) * (1. + 2. * j / (N + 4));
  for (int j = 0; j <= N; j++) {
    Wsum += wt(w[N - j]);
    Rem1 += wt(g[j]) * Wsum;
    int k = j + 1;
    Rem2 += wt(q[k]) * (1. + 2. * k / (N + 4)) * Wsum;
  }
  for (int j = N + 1; j <= N + 2; j++)
    Rem1 += wt(g[j]) * Wsum;
  for (int j = N + 2; j <= N + 3; j++)
    Rem2 += wt(q[j]) * (1. + 2. * j / (N + 4)) * Wsum;
  if (!(Qsum < .96))
    throw Bad{};
  double wtW =
      wide((Rem2 + 10 * x * A * Rem1 / (N + 1) / (N + 4)) / (1. - Qsum) * 2);
  double gt, qt, yt;
  for (int it = 0;; it++) {
    yt = wide(x * A * (Rem1 + Gsum * wtW) / (N + 1) * 1.2);
    gt = wide(yt * x * x / ((N + 2) * (N + 3)));
    qt = wide(6 * x * A * gt / ((N + 4) * (N + 5)));
    double yt1 =
        wide(x * A * (Rem1 + Gsum * wtW + gt * (Wsum + wtW)) / (N + 1));
    double wt1 =
        wide(Rem2 + 10 * yt / (N + 4) + Qsum * wtW + 3 * qt * (Wsum + wtW));
    if (yt >= yt1 && wtW >= wt1)
      break;
    if (it > 10 || !(wtW < 1.e10))
      throw Bad{};
    wtW = wt1 * 1.5;
  }

  T mG = gs.finish(1., u), F = ds.finish(1. / x, u), Q = qs.finish(x, u),
    Qx = rs.finish(1., u), Y = ys.finish(1., u), W = ws.finish(1., u);
  R.grow(mG, gt);
  R.grow(F, wide((N + 3) * gt / x));
  R.grow(Q, wide(x * qt));
  R.grow(Qx, wide((N + 5) * qt));
  R.grow(Y, yt);
  R.grow(W, wtW);
  auto mul = [&](const T &t1, const T &t2) { return R.mul(t1, t2); };
  T G2 = mul(mG, mG), G3 = mul(G2, mG), iG = R.pow(mG);
  T H = R.pow(R.scale(Q, .5), .5), A1 = mul(H, mul(F, iG));
  T L = R.plus(
      R.scale(R.plus(one, mG, -1), 2),
      mul(iG, R.plus(mul(Qx, F), mul(Q, R.plus(Y, mul(iG, mul(F, F)), -1)))));
  T iL = R.pow(L), iB = mul(mul(iG, mul(iG, iG)), iL);
  T J = mul(R.scale(mul(G, mul(P, D)), 2), mul(iB, iL));
  Acc v;
  v.prod(R.plus(R.point(4), mG, -2), mul(G2, F));
  v.prod(R.scale(Qx, 2), mul(G2, Y));
  v.prod(G3, mul(Q, W));
  v.prod(mul(Qx, mG), mul(F, F));
  v.prod(R.scale(Q, -1), mul(F, mul(F, F)));
  T p = mul(H, mul(iB, v.finish(1., u)));
  JT state = {mul(R.scale(Qx, .25), R.pow(H)), p, L, R.plus(p, A1, -3), J};
  for (int i = 0; i < 5; i++) {
    auto &out = state[i];
    u.c[i] = out.x;
    u.r[i] = out.r;
    u.s[i] = out.d;
    u.b[i][i] = 1;
    for (int j = 0; j < 9; j++)
      u.a[j][i] = out.a[j];
  }
  return u;
}
