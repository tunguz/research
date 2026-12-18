// Rigorous two-end bounds at every order. See four_localize.md.
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"

namespace one {
struct Locate : Test {
  static constexpr int limit = 36;
  long count[6]{};
  int depth = 0;

  int check(Axis ax) {
    auto [g, q, w] = ax;
    I P = (1 - q) * w, D = q * w, c = D - 2 * (1 - g) * (P - g);
    if ((2 * g * q * (1 - q) * sq(w)).lo() > (I(32) / 729.).hi() ||
        (8 * g * g * P).lo() > 1 || (g / 2 + 3 * P / 16 + D / 48).lo() > 1)
      return BOUND;

    // Only HIT boxes survive. Test both signs when a box straddles c=0.
    if ((g.lo() > .75 || w.lo() > (.625 * sq(1 - g)).hi()) &&
        w.hi() < max(.125, (2.5625 * sq(1 - g)).lo()) &&
        (c.hi() <= 0 || (w.hi() < 1.5625 && (g.lo() >= .125 || (9 * P).hi() < 4))) &&
        (c.lo() >= 0 || (w.hi() < 2.5625 && D.hi() < .53125)))
      return HIT;

    if (w.r > .25 || g.r > .0625 || q.r * w.hi() > .125)
      return OPEN;
    try {
      // Plain input coordinates, zero tangent. Use the common divided flow.
      s = t = 0;
      X x;
      try {
        x = initialDir<12>(ax, 0, 0, 0, I(w.x));
      } catch (Bad &) {
        x = initialDir<22>(ax, 0, 0, 0, I(w.x));
      }
      c = I(amp.x, amp.yr);
      for (int k = 0; k < 128; k++) {
        steps++;
        I vals[5];
        for (int j = 0; j < 5; j++)
          vals[j] = I(x[j].x, x[j].yr);
        auto [G, A, r, u, v] = vals;
        if (G.lo() >= 1 || G.hi() <= 0)
          return ESCAPE;
        I H = G * (2 * G * (1 - G) + r * A + c * u) - sq(A);
        if (H.hi() <= 0 || (8 * G * H).lo() > 1)
          return NODE;

        // The early right cap has 2 < -b*v/u < 6 with either sign of u.
        if (r.hi() <= -1) {
          I b = -r, B = .5 * sq(b) + 2 - 6 * G, X = 2 - .25 * sq(b);
          if (b.lo() >= 2.83 || (16 * B - 11 * X).lo() >= 0 ||
              (b.lo() >= 1.125 && (3 * B - 2 * X).lo() >= 0) ||
              (b.lo() >= 2 && (8 * B - 5 * X).lo() >= 0)) {
            bool failEven = u.lo() >= 0 || v.hi() <= 0 ||
                            (b * v + 2 * u).hi() < 0 || (b * v + 6 * u).lo() > 0;
            bool failOdd = u.hi() <= 0 || v.lo() >= 0 ||
                           (b * v + 2 * u).lo() > 0 || (b * v + 6 * u).hi() < 0;
            if (failEven && failOdd)
              return END;
          }
        }
        if (r.r > 2 || G.r > .3 || A.r > 2 || r.hi() <= -4 || u.r > 100 ||
            v.r > 100)
          return OPEN;
        double h = .41 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * abs(G.x));
        if (!(h > 0 && h < .5))
          throw Bad{};
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return OPEN;
  }

  void cover(Axis a, int n = 0) {
    int b = check(a);
    count[b]++;
    depth = max(n, depth);
    if (b != OPEN)
      return;
    assert(n < limit);
    double bg = a.g.r * 2, bq = a.q.r * a.w.hi(), bw = a.w.r;
    I &x = bq >= bg && bq >= bw ? a.q : bw >= bg ? a.w : a.g;
    double l = x.x - x.r, r = x.x + x.r;
    assert(x.r >= 0x1p-45);
    x.r /= 2;
    x.x -= x.r;
    assert(x.x - x.r == l && (x.x + 2 * x.r) + x.r == r);
    cover(a, n + 1);
    x.x += 2 * x.r;
    cover(a, n + 1);
  }
};
} // namespace one

int main() {
  checkEnvironment();
  one::Locate test;
  test.cover({I(.5, .5), I(.5, .5), I(24, 24)});
  auto c = test.count;
  assert(c[1] + c[2] + c[3] + c[4] + c[5] == 1 + c[0]);
  printf("PASS depth=%d samples=%ld splits=%ld bound=%ld warp=%ld "
         "energy=%ld cap=%ld retained=%ld\n",
         test.depth, test.steps, c[0], c[1], c[2], c[3], c[4], c[5]);
}
