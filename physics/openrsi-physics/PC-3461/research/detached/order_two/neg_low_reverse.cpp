// Backward from the second node. See neg_low_reverse.md.
#define PC3461_FIXED_K
#include "../zero_divided.cpp"
using namespace orderzero;

using NodeBox = std::array<I, 4>;
struct Run : Series {
  long work = 0;
  long stat[10]{};
  int depth = 0;
  int test(NodeBox ax) {
    try {
      auto [g, a, r, u] = ax;
      if (a.hi() < u.lo() || g.lo() > .80 || g.hi() < .54 || a.lo() > -.16 ||
          u.lo() > -.26 || r.hi() < -1.2 || r.lo() > -.40)
        return 1;
      I A = a / g;
      I H = g * (2 * g * (1 - g) + r * a + u) - sq(a);
      if (H.hi() <= 0 || (8 * g * H).lo() > 1)
        return 1;
      I l = 2 * g * (a + r * u) - a * u;
      I p = H / g;
      I w = sq(H) * (4 - 6 * g - sq(A) + r * A) - sq(l) + H * l * (r + A) -
            H * sq(p);
      if (w.hi() < 0 || (w - g / 256).lo() > 0)
        return 1;
      if ((4 * (6 * g - 4 + H / (g * g)) - sq(r) - 6 * r * A + 3 * sq(A)).lo() >
          0)
        return 1;

      this->p.r = {g.r, a.r, r.r, u.r};
      this->p.s = {};
      amp = make(1, 0);
      X x = {make(g.x, 0, 0), make(a.x, 0, 1), make(r.x, 0, 2), make(u.x, 0, 3),
             make(0, 0)};
      for (int i = 0; i < 5; i++)
        x[i].v[i + 4] = 1;
      change(x);
      for (int j = 0; j < 48; j++) {
        ++work;
        I G(x[0].x, x[0].yr), A(x[1].x, x[1].yr), r(x[2].x, x[2].yr),
            U(x[3].x, x[3].yr), V(-x[4].x, x[4].yr);
        if (G.hi() <= 0 || G.lo() >= 1 || V.hi() < 0 || r.lo() >= 3)
          return 2;
        I H = G * (2 * G * (1 - G) + r * A + U) - sq(A);
        if (H.hi() <= 0 || (8 * G * H).lo() > 1)
          return 2;
        if (U.lo() > 0 && A.lo() > 0) {
          if ((.5 * r * r + 2 - 6 * G).hi() <= 0)
            return 2;
          if (r.hi() <= -2.25 && (V - 3 * U).lo() >= 0)
            return 2;
        }
        if (r.hi() <= -3) {
          I b = -r;
          if (U.hi() <= 0 || (b * V - 6 * U).lo() > 0 ||
              (b * V - 2 * U).hi() < 0)
            return 3;
          if ((G + 2 * I(max(0., A.hi())) / b +
               2 * I(max(0., U.hi())) / (b * b - 6))
                  .hi() < .6875)
            return 4;
        }
        if (r.hi() <= -6 || r.r > 1.5 || G.r > .25 || V.r > 8 || U.r > 4)
          return 0;
        double h = .34 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          return 0;
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return 0;
  }
  void cover(NodeBox a, int n = 0) {
    int b = test(a);
    ++stat[b];
    depth = max(depth, n);
    if (b)
      return;
    if (n >= 48) {
      printf("FAIL");
      for (auto x : a)
        printf(" %.14g %.5g", x.x, x.r);
      puts("");
      fflush(stdout);
      exit(1);
    }
    auto &x = *std::max_element(a.begin(), a.end(),
                                [](I a, I b) { return a.r < b.r; });
    double l = x.x - x.r, h = x.x + x.r;
    x.r /= 2;
    x.x -= x.r;
    assert(x.x - x.r == l && (x.x + 2 * x.r) + x.r == h);
    cover(a, n + 1);
    x.x += 2 * x.r;
    cover(a, n + 1);
  }
};
int main(int argc, char **argv) {
  checkEnvironment();
  Run s;
  assert(argc == 5);
  for (int i = atoi(argv[1]); i < atoi(argv[2]); i++)
    for (int j = atoi(argv[3]); j < atoi(argv[4]); j++) {
      s.cover({I((i + .5) / 64, 1. / 128), I(-(j + .5) / 64, 1. / 128),
               I(-.8125, .4375), I(-.5, .25)});
      printf("PASS %d %d %d %ld %ld %ld %ld %ld %ld\n", i, j, s.depth,
             s.stat[0], s.stat[1], s.stat[2], s.stat[3], s.stat[4], s.work);
      fflush(stdout);
    }
}
