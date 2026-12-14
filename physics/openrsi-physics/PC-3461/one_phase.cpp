// Integer interval certificate for the compact phase region in ONE_PHASE.md.
// Supplied via stdin by one_phase.py, compiled with -ftrapv and assertions.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>

#ifdef NDEBUG
#error Assertions required
#endif

using namespace std;
using I = long long;
using Wide = __int128;

constexpr I S = 1000000000, DIG = 1000;
constexpr int M = 50;
constexpr I step = 5 * S / (2 * M);

I checked(Wide x) {
  assert(x >= numeric_limits<I>::min() && x <= numeric_limits<I>::max());
  return I(x);
}

// All endpoint integers stand for their values divided by S.
// The extra unit before truncating division rounds outward for both signs.
struct B {
  I l, h;
  B(I v) : l(v), h(v) {}
  B(I v, I w) : l(v), h(w) {}
};
B operator+(B a, B b) { return {a.l + b.l, a.h + b.h}; }
B operator-(B a, B b) { return {a.l - b.h, a.h - b.l}; }
B operator*(B a, B b) {
  Wide ll = Wide(a.l) * b.l, lh = Wide(a.l) * b.h;
  Wide hl = Wide(a.h) * b.l, hh = Wide(a.h) * b.h;
  return {checked((min({ll, lh, hl, hh}) - S + 1) / S),
          checked((max({ll, lh, hl, hh}) + S - 1) / S)};
}
B operator*(int a, B b) {
  assert(a >= 0);
  return {a * b.l, a * b.h};
}
B operator/(B a, int n) {
  assert(n > 0);
  return {(a.l - n + 1) / n, (a.h + n - 1) / n};
}
I divlo(I a, I b) {
  assert(b > 0);
  return checked((Wide(a) * S - b + 1) / b);
}
I sqrthi(I a) {
  assert(a >= 0);
  // The floating-point proposal is only used after an integer check.
  double v = sqrt(double(a) * S);
  assert(v >= 0 && v < 1e13);
  I upper = 1 + I(v);
  assert(Wide(upper) * upper >= Wide(a) * S);
  return upper;
}

I q[M + 1][4];

// D >= 6G - 4 + c/G, where c bounds y + k/y^2 below, y=R/G^2.
// Complete the square in G at the midpoint before taking lower bounds.
I floorD(B G, B R) {
  I g = G.l + (G.h - G.l) / 2;
  I c = 637933333;
  I t = divlo(R.l, (G * G).h), y = -divlo(-R.h, (G * G).l);
  if (t > 426000000)
    c = max(c, t + divlo(38470000, (B(t) * B(t)).h));
  if (y < 425000000)
    c = max(c, y + divlo(38470000, (B(y) * B(y)).h));
  I a = c - ((6 * B(g)) * B(g)).h;
  return 12 * g - 4 * S + divlo(a, a < 0 ? G.l : G.h);
}

I visit(int i, B P, B G, B R, int level = 0) {
  B p2 = P * P;
  I D = floorD(G, R);
  if (D > p2.h)
    return 1;
  B q0 = 6 * G - 2 * S - p2 / 2;
  B u = P - i * step;
  auto der = [&](int j) { return (q[i + 1][j] - q[i][j]) * (2 * M / 5); };
  auto get = [&](int j) { return B(q[i][j]) + u * B(der(j)); };
  B a = get(0), phi = get(2), psi = get(3);
  B V = (35 * G) / 2 - 5 * S / 2 - (35 * p2) / 16 - B(der(0)) * q0;
  B H = psi * R + B(der(2)) * q0 - (phi * P) / 2;
  B gap = B(S) + q0 * (B(q[i][1]) - B(der(3)) * R) - phi * B(D) - 2 * (P * H);
  I root = sqrthi(p2.h - D);
  I t = gap.h + (2 * (B(max(-H.l, H.h)) * B(root))).h;
  // Test positivity of the quadratic in y+a with the upper bound t.
  constexpr I C = 1160000000;
  if (t < C) {
    B det =
        (B(C) * V - B(22 * S / 10) * B(t)) * B(C - t) - B(C) * (a * a) * B(t);
    if (det.l > 0)
      return 1;
  }
  if (level >= 78) {
    fprintf(stderr, "failed phase slab %d at %lld %lld %lld\n", i, P.l, G.l,
            R.l);
    abort();
  }
  I wp = P.h - P.l, wg = 7 * (G.h - G.l), wr = 40 * (R.h - R.l);
  if (wp >= wg && wp >= wr) {
    I mid = P.l + wp / 2;
    return visit(i, {P.l, mid}, G, R, level + 1) +
           visit(i, {mid, P.h}, G, R, level + 1);
  }
  if (wg >= wr) {
    I mid = G.l + (G.h - G.l) / 2;
    return visit(i, P, {G.l, mid}, R, level + 1) +
           visit(i, P, {mid, G.h}, R, level + 1);
  }
  I mid = R.l + (R.h - R.l) / 2;
  return visit(i, P, G, {R.l, mid}, level + 1) +
         visit(i, P, G, {mid, R.h}, level + 1);
}

int main() {
  for (auto &row : q) {
    for (auto &x : row) {
      assert(scanf("%lld", &x) == 1);
      x *= DIG;
    }
    assert(row[2] >= 0);
  }
  I count = 0;
  for (int i = 0; i < M; i++)
    count +=
        visit(i, {i * step, (i + 1) * step}, {60000000, S}, {800000, 74000000});
  printf("PASS compact phase region, terminal boxes %lld\n", count);
}
