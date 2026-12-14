Box unitFrame() {
  Box a{};
  a.r.fill(1.);
  return a;
}
static const Box unit = unitFrame();
struct Aff {
  T t;
  Aff(double x) : Aff(I(x)) {}
  Aff(I x) {
    t.x = x.x;
    t.r = x.r;
    t.bounds(unit.r, unit.s);
  }
  Aff(const Box &u, int i) {
    t.x = u.c[i];
    for (int j = 0; j < 6; ++j) {
      I c = I(u.b[j][i]) * u.r[j];
      t.v[j] = c.x;
      t.r = up(t.r + c.r);
    }
    t.bounds(unit.r, unit.s);
  }
  Aff(const Acc &a) { t = a.finish(1., unit); }
  I range() const { return {t.x, t.yr}; }
};
Aff operator+(const Aff &a, const Aff &b) {
  Acc s;
  s.add(1., a.t);
  s.add(1., b.t);
  return Aff(s);
}
Aff operator-(const Aff &a, const Aff &b) {
  Acc s;
  s.add(1., a.t);
  s.add(-1., b.t);
  return Aff(s);
}
Aff operator*(const Aff &a, const Aff &b) {
  Acc s;
  s.prod(a.t, b.t);
  return Aff(s);
}
Aff sqroot(const Aff &a) {
  I s = root(I(a.t.x)), t = root(a.range());
  I rest = sq(I(0, a.t.yr)) / (2 * s * sq(s + t));
  return s + (a - Aff(a.t.x)) * inv(2 * s) + rest;
}
bool reject(const Box &u, I m, I UA) {
  Aff q(u, 0), r(u, 1), g(u, 2), f(u, 3), y(u, 4), s(u, 5);
  auto v = g * (2 * g * g * (1 - g) + q * g * y + r * g * f - q * f * f);
  auto t = v * inv(UA);
  if (t.range().lo() > 1)
    return true;
  if (t.range().lo() <= 0)
    return false;
  auto v1 = (4 - 2 * g) * g * g * f + 2 * r * g * g * y + g * g * g * s +
            r * g * f * f - q * f * f * f;
  I z = 3 * m - 1, b = 3 * m / (2 - m), A = .25 - b * b / 12, h = A / 2 + b / 4,
    l = m * (3 - b) / (6 * z);
  assert(l.hi() < .53125 && (l - h).lo() > 0 && (l - h + b / 2).hi() < 1);
  auto gamp = 1 + b / 2 * (g * inv(m) - 1) + (l - h) * (t - 1);
  auto tt = sqroot(t);
  auto w = tt * sqroot(sqroot(sqroot(sqroot(tt))));
  auto v2 = (h + (l - h) * w) * q * v1 * g;
  auto left = (r * g * .5 + b * q * f * .5 + 2 * sqroot(q * z) * gamp * g) * v *
              (1 - w);
  return (left - v2).range().hi() < 0;
}

// Slots X,t now carry their original meaning in MIDDLE_FLOW.md.
struct Extension {
  long count = 0, germs = 0, steps = 0, drop = 0, bound = 0;
  int depth = 0, maxs = 0;
  bool test(Input in, I UA) {
    ++germs;
    auto [X, t, m] = in;
    try {
      double cut = X.x > 5 ? .0625 : X.x < .625 || X.x > 3 ? .125 : .25;
      Box u = start(in, 0, 16, cut);
      u.dmode = true;
      for (int k = 0; k < 64; ++k) {
        ++steps;
        maxs = max(maxs, k);
        auto [q, r, g, f, y, s] = u.state();
        if (g.lo() > 1) {
          ++drop;
          return true;
        }
        if (q.lo() < 0 || g.lo() < 0 || g.r > .2)
          return false;
        if (k >= 3 && reject(u, m, UA)) {
          ++drop;
          return true;
        }
        double d =
            max(max(abs(u.c[0]), abs(u.c[1])), max(abs(u.c[3]), abs(u.c[2])));
        double h = d > 3 ? .0625 : d > 1.3 || abs(u.c[4]) > 1 ? .125 : .375;
        u = enclose(u, advance(u, h));
      }
    } catch (Bad &) {
    }
    return false;
  }
  bool cover(Input in, int lev = 0) {
    ++count;
    depth = max(depth, lev);
    auto [X, t, m] = in;
    I UA = 2 * m * m * m * (1 - m), g = m * X * root(t),
      P = 2 * m * (1 - m) / (X * X),
      D = 2 * m * (1 - m) * (1 - 2 * m) * X / root(t);
    if (g.lo() >= 1 || (g / 2 + 3 * P / 16 + D / 48).lo() > 1) {
      ++bound;
      return true;
    }
    double p = X.r / X.x, d = t.r / t.x, j = m.r * 8;
    if (max(p, d) < .1 && test(in, UA))
      return true;
    if (lev > 50 || count > 3000000) {
      printf("fail X %.12g+%.3g t %.12g+%.3g m %.12g+%.3g steps %ld\n", X.x,
             X.r, t.x, t.r, m.x, m.r, steps);
      return false;
    }
    I &v = j > max(p, d) ? in.m : (p >= d ? in.X : in.t);
    double x = v.x;
    v.r *= .5;
    for (int k : {-1, 1}) {
      v.x = x + k * v.r;
      assert(v.x - x == k * v.r);
      if (!cover(in, lev + 1))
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
  if (argc != 3)
    return 2;
  int i = std::atoi(argv[1]), j = std::atoi(argv[2]);
  if (j < 8 || j > 13)
    return 2;
  int scale = j < 12 ? 1 : 8;
  if (i < scale || i >= 52 * scale)
    return 2;
  // Four equal t layers followed by successively halved layers.
  double delta = std::ldexp(1., -9 - std::max(j - 11, 0));
  double left = j < 12 ? j / 256. : 13. / 256. - 4 * delta;
  Extension f;
  if (!f.cover({I((i + .5) / (4 * scale), .125 / scale), I(left + delta, delta),
                I(7. / 16, 0x1p-10)}))
    return 1;
  assert(f.count + 1 == 2 * (f.bound + f.drop));
  printf("%d %d %ld %ld %ld %ld %ld %d %d\n", i, j, f.count, f.germs, f.steps,
         f.drop, f.bound, f.depth, f.maxs);
}
