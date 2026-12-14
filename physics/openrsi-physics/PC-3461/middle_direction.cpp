// Additional exclusion for |c| >= 1, with t <= 1/2.
// Compiled with the exact same conditional flow as middle_flow.cpp.
struct Exterior : Test {
  bool outside(Input a, int level = 0) {
    auto [X, t, m] = a;
    ++cells;
    depth = max(depth, level);
    // On [1/4,1/2] the stronger positive-X threshold X>=1/t
    // applies. The tiles meeting 1/4 from below use the weaker one.
    I X6 = sq(X * X * X), t5 = sq(t * t) * t;
    if ((X6 - t5).lo() > 0 &&
        (t.x - t.r >= .25 ? (X * t).hi() < 1 : (X6 * t5).hi() < 1)) {
      ++cut;
      return true;
    }
    if ((m * X * root(t)).lo() >= 1) {
      ++cut;
      return true;
    }
    if (max(X.r, t.r) <= .015625) {
      Pars c(m, t);
      if ((m * X * root(t) / 2 + 3 * m * c.L0 / (16 * X * X)).lo() > 1) {
        ++cut;
        return true;
      }
      long before = good;
      if (test(a, c, 0) && good == before)
        return true;
    }
    if (level >= 48 || cells > 500000) {
      printf("FAIL %.10g %.10g %.10g\n", X.x, t.x, m.x);
      ++fails;
      return false;
    }
    I &v = m.r > max(X.r, t.r) * .15 ? a.m : X.r >= 2 * t.r ? a.X : a.t;
    double x = v.x;
    v.r *= .5;
    for (int sign : {-1, 1}) {
      v.x = x + sign * v.r;
      assert(v.x - x == sign * v.r);
      if (!outside(a, level + 1))
        return false;
    }
    return true;
  }
};
int main(int argc, char **argv) {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == std::numeric_limits<double>::min());
  if (argc != 2)
    return 2;
  int j = std::atoi(argv[1]);
  if (j < 1 || j >= 8)
    return 2;
  Exterior test;
  Input box{{5.125, 4.875}, {(j + .5) / 16, .03125}, {7. / 16, 0x1p-10}};
  bool ok = test.outside(box);
  test.report();
  return ok ? 0 : 1;
}
