struct Drop {};
struct Input {
  I X, t, m;
};
I direction(I X, I t, I m);
constexpr double tilt = -2.125;
I actual(Input a) { return a.t + tilt * (a.m - 7. / 16); }
T power(const Box &u, I x, double k, double a, double b, double c) {
  I center(x.x, 0x1p-46);
  auto f = [&](I y) -> I {
    if (k == 1)
      return y;
    if (k == 3)
      return y * y * y;
    if (k == -3)
      return inv(y * y * y);
    if (k == .5)
      return root(y);
    assert(k == -.5);
    return inv(root(y));
  };
  I A[] = {a, b, c};
  I z = f(center), y = z * k / center, j = y * ((k - 1) * .5) / center;
  T out;
  out.x = z.x;
  double rem = z.r, dev = 0;
  auto put = [&](int i, I d) {
    out.a[i] = d.x;
    rem += d.r * u.h[i];
    dev += d.r * u.w[i];
  };
  for (int i = 0; i < 3; i++)
    put(i, y * A[i]);
  for (int i = 0; i < 6; i++)
    put(i + 3, j * A[ii[i]] * A[jj[i]] * (ii[i] == jj[i] ? 1 : 2));
  if (k != 1) {
    I lo = x.lo();
    if (lo.x <= 0)
      throw Bad{};
    I v = f(lo) * k * (k - 1) * (k - 2) / (6 * lo * lo * lo);
    double h = v.mag() * x.r * x.r;
    rem += h * x.r;
    dev += 3 * h * (abs(a) * u.w[0] + abs(b));
  }
  out.r = wide(rem);
  out.d = wide(dev);
  out.bounds(u);
  return out;
}
Box start(Input in, int dir, int N, double cut) {
  auto [X, S, m] = in;
  I t = actual(in);
  assert(dir == 1);
  Box u{};
  u.slope = X * direction(X, t, m) / t;
  u.w = {u.slope.mag(), 1., 0.};
  if (u.w[0] > 1.e5)
    throw Bad{};
  u.h = {X.r, S.r, m.r};
  for (int j = 0; j < 6; j++) {
    int a = ii[j], b = jj[j];
    u.h[3 + j] = up(u.h[a] * u.h[b]);
    u.w[3 + j] = up(u.h[a] * u.w[b] + u.h[b] * u.w[a]);
  }
  auto prod = [&](T a, T b) {
    Acc c;
    c.prod(a, b);
    return c.finish(1., u);
  };
  auto x = [&](double k) { return power(u, X, k, 1, 0, 0); };
  auto v = [&](double k) { return power(u, t, k, 0, 1, tilt); };
  T mt = power(u, m, 1, 0, 0, 1);
  auto L = [&](double b) {
    Acc c;
    c.add(2.);
    c.add(-b, mt);
    return c.finish(1., u);
  };
  T g = prod(mt, prod(x(1), v(.5)));
  T l = prod(L(2), prod(x(-3), v(-.5)));
  T j = prod(L(4), prod(x(3), v(-.5)));
