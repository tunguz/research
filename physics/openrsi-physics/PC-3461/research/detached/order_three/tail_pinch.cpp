// Positive inward W at both axes. See tail_pinch.md.
#define PC3461_GATE_TEST
#include "../positive_orders/one.cpp"

namespace one {
struct Pinch : Test {
  long total[5]{};
  int deepest = 0;
  enum Decision { split, bounds, escape, growth, rise };

  Decision decide(Axis box) {
    try {
      auto [g, q, w] = box;
      I P = (1 - q) * w, D = q * w;
      if ((g * g * P).lo() >= 0x1p-10 ||
          (D - 2 * (1 - g) * (P - g)).lo() >= 0 ||
          (g / 2 + 3 * P / 16 + D / 48).lo() > 1)
        return bounds;
      // No tilt and no angular derivative.
      s = t = 0;
      X x;
      try {
        x = initialDir<12>(box, 0, 0, 0, I(w.x));
      } catch (Bad &) {
        x = initialDir<22>(box, 0, 0, 0, I(w.x));
      }
      I lambda(amp.x, amp.yr);
      for (int n = 0; n < 120; n++) {
        ++steps;
        std::array<I, 5> values;
        for (int k = 0; k < 5; k++)
          values[k] = I(x[k].x, x[k].yr);
        auto [G, A, r, u, v] = values;
        if (G.lo() >= 1 || G.hi() <= 0)
          return escape;
        I U = lambda * u, V = -lambda * v;
        I H = G * (2 * G * (1 - G) + r * A + U) - sq(A);
        if (H.hi() <= 0 || (8 * G * H).lo() > 1)
          return escape;
        // Successive strict positive samples less than .51 apart
        // certify that this sample still precedes the first node.
        if (v.lo() <= 0)
          return split;
        I S = 2 * G * (A + r * U) + G * G * V - A * U;
        if ((G * S + A * H).hi() <= 0 || r.hi() <= -2)
          return growth;
        if (G.hi() < 1 - 0x1p-11 && (G * H).lo() >= 0x1p-10)
          return growth;
        if (G.lo() > .15 && G.hi() < .94 && r.hi() < 3 &&
            (r - 7 * G).hi() < .075 &&
            (A.hi() < 0 || (A.lo() > 0 && (r * G - 3 * A).lo() > 0)))
          return rise;
        double h = .42 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < .51))
          return split;
        x = step(x, h);
      }
    } catch (Bad &) {
    }
    return split;
  }

  void cover(Axis box, int depth = 0) {
    auto status = decide(box);
    ++total[status];
    deepest = max(deepest, depth);
    if (status != split)
      return;
    if (depth >= 40) {
      printf("OPEN g=%.17g q=%.17g w=%.17g\n", box.g.x, box.q.x, box.w.x);
      std::exit(1);
    }
    double g = box.g.r, q = box.q.r, w = 8 * box.w.r;
    I &f = q >= g && q >= w ? box.q : w >= g ? box.w : box.g;
    double lo = f.x - f.r, hi = f.x + f.r;
    assert(f.r >= 0x1p-45);
    f.r *= .5;
    f.x -= f.r;
    assert(f.x - f.r == lo && f.x + 2 * f.r + f.r == hi);
    cover(box, depth + 1);
    f.x += 2 * f.r;
    cover(box, depth + 1);
  }

  void run() {
    for (int i = 0; i < 13; i++)
      for (int j = 0; j < 86; j++)
        for (int k = 0; k < 55; k++) {
          I w = k < 48    ? I((k + .5) / 32, 1. / 64)
                : k < 53  ? I(1.5 + (k + .5 - 48) / 2, 1. / 4)
                : k == 53 ? I(10, 6)
                          : I(32, 16);
          cover(Axis{I((i + .5) / 128, 1. / 256), I((j + .5) / 128, 1. / 256),
                     w});
        }
    assert(13 * 86 * 55 + total[split] ==
           total[bounds] + total[escape] + total[growth] + total[rise]);
    printf(
        "PASS 1118 squares, %ld leaves, %ld bounds, %ld escapes, %ld growth, "
        "%ld rise, %ld states, depth %d\n",
        13 * 86 * 55 + total[split], total[bounds], total[escape],
        total[growth], total[rise], steps, deepest);
  }
};
} // namespace one
int main() {
  checkEnvironment();
  one::Pinch{}.run();
}
