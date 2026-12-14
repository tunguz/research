// Only the homogeneous errors rotate. The four parameter columns
// continue in the original coordinates.
Box advance(Box u, double h);
void frame(Box &u, const M &prop, const V &e, const V &f) {
  M q = prop;
  chooseFrame(q);
  MI a = invert(q);
  V r{}, s{};
  for (int i = 0; i < 5; i++) {
    double x = 0, y = 0;
    for (int j = 0; j < 5; j++) {
      x += a[i][j].mag() * e[j];
      y += a[i][j].mag() * f[j];
      I t = 0;
      for (int k = 0; k < 5; k++)
        t = t + a[i][k] * prop[j][k];
      x += t.mag() * u.r[j];
      y += t.mag() * u.s[j];
    }
    r[i] = wide(x);
    s[i] = wide(y);
  }
  u.r = r;
  u.s = s;
  u.b = q;
}
Box advance(Box u, double h) {
  End e = rawstep(u, h);
  u.c = e.c;
  u.y = e.y;
  u.a = e.a;
  u.l = e.l;
  frame(u, e.b, e.e, e.d);
  u.t += h;
  return u;
}
// Narrow the original coordinates and the error coordinates at a
// stable point. Never differentiate the clipping operation.
void restrictLinear(Box &u, int index, double low, double high) {
  V r = u.r;
  Four h = u.h;
  double shift[9]{};
  bool changed = false;
  auto basis = [&](int i, int k) { return i < 4 ? u.a[i][k] : u.b[i - 4][k]; };
  auto rad = [&](int i) { return i < 4 ? u.h[i] : u.r[i - 4]; };
  for (int i = 0; i < 9; i++) {
    double v = basis(i, index);
    if (abs(v) < 1.e-9)
      continue;
    double t = 0;
    for (int j = 0; j < 9; j++)
      if (i != j)
        t += abs(basis(j, index)) * rad(j);
    I other(u.c[index], wide(t));
    I s = (I(low) - other) / v, b = (I(high) - other) / v;
    if (v < 0)
      std::swap(s, b);
    double l = max(-rad(i), s.lo()), m = min(rad(i), b.hi());
    if (l > m)
      throw Drop{};
    if (m - l < 1.9 * rad(i)) {
      shift[i] = .5 * (l + m);
      (i < 4 ? h[i] : r[i - 4]) = up(max(m - shift[i], shift[i] - l));
      changed = true;
    }
  }
  if (!changed)
    return;
  V err{}, err1{};
  for (int k = 0; k < 5; k++) {
    I c = u.c[k], y = u.y[k];
    for (int i = 0; i < 9; i++)
      c = c + I(basis(i, k)) * shift[i];
    for (int i = 0; i < 4; i++)
      y = y + I(u.l[i][k]) * shift[i];
    u.c[k] = c.x;
    u.y[k] = y.x;
    err[k] = c.r;
    err1[k] = y.r;
  }
  MI b = invert(u.b);
  for (int i = 0; i < 5; i++) {
    double t = r[i], s = u.s[i];
    for (int j = 0; j < 5; j++) {
      t += b[i][j].mag() * err[j];
      s += b[i][j].mag() * err1[j];
    }
    u.r[i] = wide(t);
    u.s[i] = wide(s);
  }
  u.h = h;
}
