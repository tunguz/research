bool cover(Input a, int level = 0) {
  ++cells;
  depth = max(depth, level);
  I X = a.X, t = actual(a), m = a.m;
  if (t.hi() <= 51. / 1024 || t.lo() >= 1. / 16) {
    ++cut;
    return true;
  }
  I angle(0, 1);
  try {
    angle = logarithm(affine(t, m) / (X * root(t))) / (-logarithm(t));
    I U = square(square(angle)),
      delta = t - sq(1 - 2 * m) * (1 - m) / (2 * m * m * m);
    if (angle.mag() <= 1. / 256 || lowerAbs(angle) >= 23. / 128 ||
        (delta - 10 * U).hi() <= -1. / 1024 ||
        (delta - 16 * U).lo() >= 1. / 1024) {
      ++cut;
      return true;
    }
  } catch (Bad &) {
  }
  if (X.r <= .015625 && test(a, Pars(m, t), 1))
    return true;
  if (level >= 56 || min(X.r, a.t.r) <= 0x1p-39 || ++restarts > 300000) {
    if (fails++ < 2)
      printf("FAIL X%.13g±%.2g S%.13g±%.2g m%.11g±%.2g c%.8g steps%ld lev%d\n",
             X.x, X.r, a.t.x, a.t.r, m.x, m.r, angle.x, work, level);
    return false;
  }
  double amp = std::max(.004, abs(angle.x));
  double scale = (X.x < 1.2 ? 1.1 : 2.) / amp;
  double peak = max(X.r, m.r * (X.x < 1.25 ? 9. : 16.));
  I &v = a.t.r * scale > peak ? a.t : peak > X.r ? a.m : a.X;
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
  if (argc != 3)
    return 2;
  int i = std::atoi(argv[1]), j = std::atoi(argv[2]);
  if (i < 10 || i >= 40 || j < 48 || j >= 67)
    return 2;
  Input a{{(i + .5) / 16, 1. / 32},
          {(j + .5) / 1024, 1. / 2048},
          {7. / 16, 1. / 1024}};
  Test test;
  bool ok = test.cover(a);
  test.report();
  return ok ? 0 : 1;
}
