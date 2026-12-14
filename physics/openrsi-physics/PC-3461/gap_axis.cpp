// Regular Taylor series in the square of T. Work directly in the same
// first-degree parameter models as in the interior.
struct Drop {};
struct Input {
  I X, t, m;
};
I direction(I X, I t, I m);
template <class D> std::array<D, 6> jets(D X, D t, D m, D slope, int dir) {
  D a = root(t), b = X * X * X;
  D g = m * X * a, l = (2 - 2 * m) / (b * a), j = (2 - 4 * m) * b / a;
  D x = slope / X, s = inv(2 * t);
  if (dir == 0) {
    x = inv(X);
    s = D(0.);
  }
  return {g, l, j, g * (x + s), l * (-3 * x - s), j * (3 * x - s)};
}
Box start(Input in, int dir, int N, double cut) {
  auto [X, t, m] = in;
  I slope = dir == 0 ? I(0) : X * direction(X, t, m) / t;
  Box u{};
  u.h = {X.r, t.r, m.r, slope.r};
  auto d = jets(AD(X, 1, 0, 0), AD(t, 0, 1, 0), AD(m, 0, 0, 1), AD(slope), dir);
  auto c = jets(I(X.x), I(t.x), I(m.x), I(slope.x), dir);
  T init[3]{};
  for (int i = 0; i < 3; i++) {
    T &v = init[i];
    v.x = c[i].x;
    v.y = c[i + 3].x;
    double a = c[i].r, b = c[i + 3].r;
    I w[] = {d[i].u, d[i].v, d[i].w, I(0)};
    I f[] = {d[i + 3].u, d[i + 3].v, d[i + 3].w, d[i].u};
    for (int k = 0; k < 4; k++) {
      v.a[k] = w[k].x;
      v.l[k] = f[k].x;
      a += w[k].r * u.h[k];
      b += f[k].r * u.h[k];
    }
    v.r = wide(a);
    v.d = wide(b);
    v.bounds(u);
  }
  JT y[32]{};
  assert(N >= 8 && N <= 30);
  auto &[g, l, j] = init;
  Acc r0, p0, h0;
  r0.add(3, g);
  r0.add(-1.);
  p0.add(6, g);
  p0.add(1., l);
  p0.add(1., j);
  p0.add(-4.);
  h0.add(1.);
  h0.add(-1., l);
  h0.add(.5, j);
  y[0] = {r0.finish(1. / 6, u), p0.finish(.25, u), l, h0.finish(.5, u), j};
  const double f = cut * cut;
  for (int n = 1; n <= N; n++) {
    Acc R, P, L, H, J, Z;
    for (int i = 0; i < n; i++) {
      auto &[r, p, l, h, j] = y[i];
      auto &[r1, p1, l1, h1, j1] = y[n - 1 - i];
      R.prod(r, r1);
      P.prod(r, p1);
      L.prod(l, h1);
      H.prod(r, h1);
      J.prod(j, p1);
      J.prod(j, h1);
      Z.prod(p, p1);
      Z.prod(p, h1);
      Z.prod(h, h1);
    }
    auto &[r, p, l, h, j] = y[n];
    Acc u1, v, w, q;
    q.add(-1., J);
    l = L.finish(f / (2 * n), u);
    j = q.finish(f / (2 * n), u);
    u1.add(1., P);
    u1.add(-1. / 3, Z);
    p = u1.finish(f / (2 * n), u);
    v.add(-f, H);
    v.add(-1., l);
    v.add(.5, j);
    h = v.finish(1. / (2 * n + 2), u);
    w.add(f, P);
    w.add(-f, R);
    w.add(-f / 6, Z);
    w.add(1., p);
    w.add(-.25, l);
    w.add(-.25, j);
    r = w.finish(1. / (2 * n + 3), u);
  }
  Abs all, rem, e;
  for (int n = 0; n <= N; n++) {
    Abs x;
    x.add(y[n]);
    all.add(y[N - n]);
    rem.bilinear(1, x, all);
  }
  all.grow(1.);
  rem.grow(1.);
  for (int it = 0;; it++) {
    Abs v = rem;
    v.bilinear(1, e, all);
    v.bilinear(1, all, e);
    v.bilinear(1, e, e);
    for (auto w : {&v.a, &v.b}) {
      auto &[r, p, l, h, j] = *w;
      p = wide(f * p / (2 * N + 2));
      l = wide(f * l / (2 * N + 2));
      j = wide(f * j / (2 * N + 2));
      h = wide((f * h + l + .5 * j) / (2 * N + 4));
      r = wide((f * r + p + .25 * (l + j)) / (2 * N + 5));
    }
    if (e.dominates(v))
      break;
    if (it > 15)
      throw Bad{};
    e = v;
    e.grow(1.25);
  }
  for (int i = 0; i < 5; i++) {
    Acc w;
    double a = i == 0 || i == 1 || i == 3 ? cut : 1.;
    if (i == 0)
      w.add(1. / cut);
    for (int j = 0; j <= N; j++)
      w.add(a, y[j][i]);
    T out = w.finish(1., u);
    u.c[i] = out.x;
    u.y[i] = out.y;
    for (int k = 0; k < 4; k++) {
      u.a[k][i] = out.a[k];
      u.l[k][i] = out.l[k];
    }
    u.r[i] = wide(out.r + a * e.a[i]);
    u.s[i] = wide(out.d + a * e.b[i]);
    u.b[i][i] = 1.;
  }
  return u;
}
