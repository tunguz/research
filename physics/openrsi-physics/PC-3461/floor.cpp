struct Floor {
  long count = 0, germs = 0, steps = 0, drop = 0, bound = 0, fail = 0;
  int depth = 0, maxs = 0;
  bool test(Input in, I UA) {
    ++germs;
    auto [P, D, m] = in;
    try {
      double cut = P.x * D.x < .025 || D.x > 16 || P.x > 3 ? .0625
                   : D.x > 4 || P.x > 1                    ? .125
                                                           : .25;
      Box u = start(in, 0, 16, cut);
      u.dmode = true;
      for (int k = 0; k < 64; ++k) {
        ++steps;
        maxs = max(maxs, k);
        auto [q, r, g, f, y, s] = u.state();
        I v = g * (2 * g * g * (1 - g) + q * g * y + r * g * f - q * f * f);
        if ((v - UA).lo() > 0 || g.lo() > 1) {
          ++drop;
          return true;
        }
        if (q.lo() < 0 || g.lo() < 0 || g.r > .2)
          return false;
        if (f.lo() > 0 && g.lo() > .15) {
          I gmin = g.lo(), amin = (q * f / g).lo();
          for (int i = 0; i < 16 && amin.lo() > 0; ++i) {
            I w = i / 16., Q = q + r * w + 2 * w * w, R = r + 4 * w;
            amin = amin + (gmin - 1) / 8;
            if (amin.lo() > 0) {
              I x = amin / (16 * I(max(Q.hi(), (Q + R / 16 + 1. / 128).hi())));
              gmin = gmin * (1 + x + x * x / 2);
              if (gmin.lo() > 1) {
                ++drop;
                return true;
              }
            }
          }
        }
        if (v.lo() > 0) {
          I t = v / UA;
          I z = 3 * m - 1, b = 3 * m / (2 - m), A = .25 - b * b / 12,
            h = A / 2 + b / 4, l = m * (3 - b) / (6 * z);
          assert(l.hi() < .53125 && (l - h).lo() > 0 &&
                 (l - h + b / 2).hi() < 1);
          I gamp = 1 + b / 2 * (g / m - 1) + (l - h) * (t - 1);
          I v1 = (4 - 2 * g) * g * g * f + 2 * r * g * g * y + g * g * g * s +
                 r * g * f * f - q * f * f * f;
          I t0 = t.lo(), w = root(t0) * root(root(root(root(root(t0)))));
          if (w.hi() < 1) {
            I rate = (h + l * w / (1 - w)) * q * v1 / v;
            if ((r / 2 + b * q * f / (2 * g) + 2 * root(q * z) * gamp - rate)
                    .hi() < 0) {
              ++drop;
              return true;
            }
          }
        }
        double d =
            max(max(abs(u.c[0]), abs(u.c[1])), max(abs(u.c[3]), abs(u.c[2])));
        double h = d > 3             ? .0625
                   : d > 1.3         ? .125
                   : abs(u.c[4]) > 1 ? .125
                                     : .375;
        u = enclose(u, advance(u, h));
      }
    } catch (Bad &) {
    }
    return false;
  }
  bool cover(Input in, double upper, int lev = 0) {
    ++count;
    auto [P, D, m] = in;
    depth = max(depth, lev);
    I UA = m * m * m * (2 - 2 * m), K = UA * (2 - 2 * m) * (2 - 4 * m);
    I g = K / (2 * P * D);
    I t = g * g * P / UA;
    if (g.lo() >= 1 || (g / 2 + 3 * P / 16 + D / 48).lo() > 1 ||
        t.lo() > upper) {
      ++bound;
      return true;
    }
    double p = P.r / P.x, d = D.r / D.x, j = m.r * 3;
    if (max(p, d) < .1 && test(in, UA))
      return true;
    if (lev > 50 || count > 2000000) {
      printf("fail P %.12g+%.3g D %.12g+%.3g m %.12g+%.3g t %.15g g %.15g "
             "steps %ld\n",
             P.x, P.r, D.x, D.r, m.x, m.r, t.x, g.x, steps);
      ++fail;
      return false;
    }
    I &v = j > max(p, d) ? in.m : (p >= d ? in.X : in.t);
    double x = v.x;
    v.r *= .5;
    for (int k : {-1, 1}) {
      v.x = x + k * v.r;
      assert(v.x - x == k * v.r);
      if (!cover(in, upper, lev + 1))
        return false;
    }
    return true;
  }
};
int main(int argc, char **argv) {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double subnormal = std::numeric_limits<double>::min() / 2;
  assert(subnormal > 0 &&
         subnormal + subnormal == std::numeric_limits<double>::min());
  if (argc != 2)
    return 2;
  int i = std::atoi(argv[1]);
  if (i < -12 || i > 2)
    return 2;
  constexpr double upper = 1. / 32;
  Floor f;
  for (int j = -4; j < 6; ++j) {
    double p = std::ldexp(1., i), d = std::ldexp(1., j);
    if (!f.cover({I(1.5 * p, p * .5), I(1.5 * d, d * .5), I(7. / 16, 0x1p-10)},
                 upper))
      return 1;
  }
  printf(
      "%d count %ld germs %ld steps %ld drop %ld bound %ld depth %d maxs %d\n",
      i, f.count, f.germs, f.steps, f.drop, f.bound, f.depth, f.maxs);
  assert(f.fail == 0 && f.count + 10 == 2 * (f.drop + f.bound));
  return 0;
}
