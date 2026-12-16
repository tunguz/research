"""Exact tests of the order-zero prescribed slope calculator."""

from fractions import Fraction as Q
from math import comb
import sympy as sp

from zero_ratio import MAX, K0, count, affine_bounds, limit_signs

if not __debug__:
    raise RuntimeError("Enable assertions")

x, t, n = sp.symbols("x t n")
A = 1 - x * x
B = A * (1 + t * x)
a = (n + 1) * (n + 4) * (n + 7) / (2 * n + 7)
c = n * (n + 3) * (n + 6) / (2 * n + 7)
assert sp.cancel(a + c - n * (n + 7) - 4) == 0
assert sp.cancel(n * (n + 7) + 28 + 4 * n - (n + 4) * (n + 7)) == 0
assert sp.cancel(a * (n + 6) / (n + 1) - 4 * (n + 6) - c) == 0
for i in range(20):

    def p(j):
        return sp.gegenbauer(j, sp.Rational(7, 2), x) if j >= 0 else 0

    y = p(i)
    L = -B * y.diff(x, 2) - 4 * B.diff(x) * y.diff(x) + 28 * t * x * y
    assert y.subs(x, 1) == comb(i + 6, 6)
    assert (
        sp.expand(
            L
            - i * (i + 7) * y
            - t * (a.subs(n, i) * p(i + 1) + c.subs(n, i) * p(i - 1))
        )
        == 0
    )
# log 2 > 2/3 by the atanh series, and log(7/4) < .6058.
assert Q(2, 3) > Q(".606")
assert 1 + Q(".6058") + Q(".6058") ** 2 / 2 > Q(7, 4)
assert Q(9, 16) * (1 + Q(4, 8)) == Q(27, 32)
print("PASS moment recurrence, first 20 exact operator identities and tail bound")

D = 10**50
F = 343324926898649212049411492333161015279261217205420
assert limit_signs(Q(F, D), 128) == (-1, -1)
assert limit_signs(Q(F + 1, D), 128) == (1, 1)
print("PASS limiting larger-to-smaller ratio in", f"({F}/{D}, {F+1}/{D})")

assert affine_bounds(1) == (K0, K0)
assert affine_bounds(MAX) == (0, 0)
assert count(K0, 1) == (0, 0)
assert count(K0 / 1000, 1) == (1, 1)
assert count(K0 / 4, 3) == (0, 2) and count(K0 / 4, Q(1, 3)) == (2, 0)
assert count(K0 / 10, 3) == (1, 1)
assert count(K0 / 4, Q(5, 2)) == (1, 1)
assert count(K0 / 2, Q(5, 2)) == (0, 2)
assert count(K0 / 10, 4) is None
assert count(K0 / 4, Q(25, 6)) == (0, 0)
assert count(K0 / 4, Q(6, 25)) == (0, 0)
assert count(3 * K0 / 4, 2) == (0, 0)
assert count(9 * K0 / 10, Q(11, 10)) == (1, 1)
assert count(K0 / 2, MAX) is None
assert count(3 * K0 / 4, Q(7, 4)) == (1, 1)
for ratio in [Q(9, 8), Q(5, 2), Q(3), Q(17, 5)]:
    l, h = affine_bounds(ratio)
    assert 0 < l < h < K0 and h - l < Q(1, 10**18)
    assert (l, h) == affine_bounds(1 / ratio)
    if h < K0 / 4:
        assert count(l, ratio) is None
        assert count(l - Q(1, 10**18), ratio) == (1, 1)
        assert count(h + Q(1, 10**18), ratio) == (0, 2)
assert affine_bounds(Q(1000, 354))[0] > K0 / 4 > affine_bounds(Q(1000, 351))[1]
print("PASS angular and reciprocal slope tests, affine bracket and precision guard")
