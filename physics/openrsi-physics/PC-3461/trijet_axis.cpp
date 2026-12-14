struct Input {
  I G, L, J;
};
I logarithm(I);
struct Shear {
  double a = 0, b = 0, l = 0, j = 0;
  I eval(Input in) const { return in.G + a * (in.L - l) + b * (in.J - j); }
  I center(Input in) const {
    return I(in.G.x) + a * (I(in.L.x) - l) + b * (I(in.J.x) - j);
  }
};
Box start(Input in, I t, int N, double cut, Shear sh) {
  auto [G, L, J] = in;
  G = sh.eval(in);
  auto bisect = [&](bool lower) {
    double l = 0, r = .5;
    for (int i = 0; i < 18; i++) {
      double y = (l + r) * .5;
      I x = y;
      I f = 4 * (1 - x) * (G * G * G * L - x * x * x) - L * J * x * x * x;
      if (lower ? f.lo() > 0 : f.hi() > 0)
        l = y;
      else
        r = y;
    }
    return lower ? l : r;
  };
  I a = bisect(true), b = bisect(false);
  I h = (a + b) * .5 + I(0, 1) * (b - a) * .5;
  I t0 = 1 / (1 + J * L / (4 * (1 - h)));
  I chi = (2 - t0) / (3 + h * (1 - t0) / (1 - h));
  I S = chi - logarithm(t0 * L) / (3 * logarithm(t));
  Box u{};
  u.slope = {G * S - sh.a * L * (1 - 3 * S) - sh.b * J * (3 * S - 2),
             L * (1 - 3 * S), J * (3 * S - 2)};
  u.w = {u.slope[0].mag(), u.slope[1].mag(), u.slope[2].mag()};
  u.h = {in.G.r, L.r, J.r};
  for (int k = 0; k < 3; k++)
    if (u.w[k] > 1.e9 || u.h[k] > 2)
      throw Bad{};
  for (int k = 0; k < 6; k++) {
    int i = ii[k], j = jj[k];
    u.h[3 + k] = up(u.h[i] * u.h[j]);
    u.w[3 + k] = up(u.h[i] * u.w[j] + u.h[j] * u.w[i]);
  }
  T g{}, l{}, j{};
  I C = sh.center(in);
  g.x = C.x;
  g.r = C.r;
  g.a[1] = sh.a;
  g.a[2] = sh.b;
  l.x = L.x;
  j.x = J.x;
  g.a[0] = l.a[1] = j.a[2] = 1.;
  g.bounds(u);
  l.bounds(u);
  j.bounds(u);
