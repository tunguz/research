// Evaluate the direction at fixed c on the face D_0=0.
I logPoint(double a) {
  if (!(a > 0))
    throw Bad{};
  int n;
  I x = std::frexp(a, &n);
  I t = (x - 1) / (x + 1), v = 0.;
  for (int j = 35; j >= 1; j -= 2)
    v = I(1.) / j + t * t * v;
  return n * I(.6931471805599453, 1.e-15) + 2 * t * v + I(0., 0x1p-50);
}
I logI(I a) {
  double lo = logPoint(a.lo()).lo(), hi = logPoint(a.hi()).hi();
  return I(lo, wide(hi - lo));
}
I fourth(I a) { return root(root(a)); }
Box axis(const Jet &j, double x, int N, double *splitratio) {
  int pair = j.pair;
  bool weighted = j.t.lo() <= 0;
  I den = j.r * logI(2 * j.r);
  if (den.lo() <= 0)
    throw Bad{};
  double top = j.t.hi();
  if (weighted && top > .01)
    throw Bad{};
  I slope = weighted ? I(0., (top * logPoint(top) / den).mag())
                     : j.t * logI(j.t) / den;
  auto c = initial(N, pair, x, I(j.r.x), I(j.t.x));
  auto v = initial(N, pair, x, AD(j.r, 1., 0., 0.), AD(j.t, 0., 1., 0.));
  bool vertex = c[2].x < .25;
  double rel = -1.;
  if (vertex && j.t.lo() <= 0.001) {
    I t(0., up(abs(j.t.x) + j.t.r));
    auto w = initial(N, pair, x, AD(j.r, 1., 0., 0.), AD(t, 0., 1., 0.));
    if (weighted && w[2].v.lo() > 0) {
      I factor = fourth(2048 * top * I(w[2].v.mag()));
      rel = (factor *
             (w[2].w.mag() + w[2].v.mag() * I(logPoint(top).mag()) / den) /
             w[2].v.lo())
                .mag();
    }
    // L(r,0)=0 also gives L_r(r,0)=0.
    I a = w[2].w * j.t, y = w[2].v * I(j.t.x);
    if (a.r < v[2].u.r)
      v[2].u = a;
    if (y.r < c[2].r)
      c[2] = y;
  }
  if (weighted && !vertex)
    throw Bad{};
  if (!weighted && vertex && v[2].x.lo() > 0)
    rel = divpos(v[2].u + slope * v[2].v, v[2].x).mag();
  Box u{};
  End e{};
  u.r[0] = j.r.r;
  // State errors use delta theta - slope * delta r in column 1.
  u.weighted = weighted;
  u.r[1] = wide(j.t.r + j.r.r * slope.mag());
  u.s[0] = 1.;
  u.vertex = vertex;
  u.dmode = false;
  e.rel = rel;
  for (int i = 0; i < 4; i++) {
    c[i].check();
    v[i].u.check();
    v[i].v.check();
    if (!vertex && i == 2)
      c[i] = c[i] - 1.;
    e.c[i] = c[i].x;
    I dir = v[i].u + slope * v[i].v;
    e.e[i] = wide(c[i].r + j.r.r * dir.r + u.r[1] * v[i].v.r);
    e.b[0][i] = dir.x;
    e.b[1][i] = v[i].v.x;
    e.d[i] = dir.r;
  }
  *splitratio = j.r.r * norm(e.b[0]) / (1.e-60 + j.t.r * norm(e.b[1]));
  // Complete columns with the two axes yielding largest approximate
  // determinant.
  double best = 0;
  int k = 0, l = 1;
  for (int i = 0; i < 4; i++)
    for (int j = i + 1; j < 4; j++) {
      double d = abs(e.b[0][i] * e.b[1][j] - e.b[1][i] * e.b[0][j]);
      if (d > best) {
        best = d;
        k = i;
        l = j;
      }
    }
  int d = 2;
  for (int i = 0; i < 4; i++)
    if (i != k && i != l)
      e.b[d++][i] = 1.;
  return enclose(u, e);
}
