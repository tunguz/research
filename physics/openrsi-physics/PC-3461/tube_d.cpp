bool cover(Input a, int level = 0) {
  ++cells;
  depth = max(depth, level);
  I X = a.X, S = a.t, m = a.m;
  I angle(0, 1);
  try {
    angle = angleBound(a);
    if (angle.mag() <= 1. / 53000 || lowerAbs(angle) >= 1. / 256) {
      ++cut;
      return true;
    }
  } catch (Bad &) {
  }
  if (test(a, Pars(m, actual(a)), 1))
    return true;
  if (level >= 68 || min(X.r, S.r) <= 0x1p-48 || ++restarts > 300000) {
    if (fails++ < 2)
      printf("FAIL X%.13g±%.2g S%.16g±%.2g m%.11g±%.2g c%.8g steps%ld lev%d\n",
             X.x, X.r, S.x, S.r, m.x, m.r, angle.x, work, level);
    return false;
  }
  double d = std::max(.00005, abs(X.x - 1));
  double scale = min(.24 / d, std::sqrt(.08 / S.r));
  double peak = max(X.r, m.r * 10.);
  I &v = S.r * scale > peak ? a.t : peak > X.r ? a.m : a.X;
  double x = v.x;
  v.r *= .5;
  for (int i : {-1, 1}) {
    v.x = x + i * v.r;
    assert(v.x - x == i * v.r);
    if (!cover(a, level + 1))
      return false;
  }
  return true;
}
void report() {
  printf("cells %ld depth %d failed %ld good %ld exclusions %ld cut %ld "
         "germs %ld steps %ld\n",
         cells, depth, fails, good, excluded, cut, germs, used);
  fflush(stdout);
}
}
;
int main(int argc, char **argv) {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0 && half + half == std::numeric_limits<double>::min());
  std::setvbuf(stdout, nullptr, _IOLBF, 0);
  if (argc != 4)
    return 2;
  int i = std::atoi(argv[1]), j = std::atoi(argv[2]);
  if (i < -32 || i >= 32 || j < -1 || j >= 1)
    return 2;
  int k = std::atoi(argv[3]);
  int n = (i == -1 || i == 0) ? 32 : 1;
  if (k < 0 || k >= n)
    return 2;
  Input a{{1 + (i + .5) / 1024, 1. / 2048},
          {1 + (j + .5) / 32, 1. / 64},
          {7. / 16 + (2 * k + 1 - n) * 0x1p-10 / n, 0x1p-10 / n}};
  Test test;
  bool ok = test.cover(a);
  test.report();
  return ok ? 0 : 1;
}
