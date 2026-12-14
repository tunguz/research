"""Exact arithmetic in SCALED_CORE.md, incl. the scaled cut lengths."""

from fractions import Fraction as Q
from math import factorial

from sympy import cancel, symbols

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exp_low(t):
    return sum(Q(t) ** k / factorial(k) for k in range(30))


def exp_high(t):
    x = Q(t)
    assert 0 <= x < 30
    return exp_low(x) + x**30 / factorial(30) / (1 - x / 31)


m, G, L, J, p, v, r, Z = symbols("m G L J p v r Z")
a, b, d = 2 * (1 - m), 2 * (1 - 2 * m), 3 * m - 1
k = 6 * m / (6 - 8 * m)
H, D = 2 * G + L - 2, 6 * G + L + J - 4
A = 6 * G - 2 + k * H - 3 * D / 2
rs, vs, ps = 6 * G - 2 - r**2 / 2, H - r * v / 2, D - r * p / 2
assert cancel(rs + k * vs - 3 * ps / 2 + r * (r + k * v - 3 * p / 2) / 2 - A) == 0
base = {G: m, L: a, J: b}
assert cancel(A.subs(base) - 2 * d) == 0
assert cancel((G * A.diff(G) - 3 * L * A.diff(L) + 3 * J * A.diff(J)).subs(base)) == 0
assert cancel((-L * A.diff(L) + 2 * J * A.diff(J)).subs(base) - (3 * d - k * a)) == 0
assert cancel((k * a / 3 - d) * (6 - 8 * m) - 2 * (1 - 2 * m) * (3 - 5 * m)) == 0
print("PASS radial correction, tangent and sign over the entire upper root range")

assert 6100000 * 200 * 100**2 == 122 * 10**11
assert exp_high("1.5") < 5
assert 2 * (1 / exp_high(".5") - Q(".5")) > Q(".16")
assert exp_high(".385") < Q(3, 2)
assert exp_low(4) > 7
assert Q(9, 4) * exp_high(".75") < 5
assert Q("1.5") ** 2 / (4 * Q(".375")) + Q("1.5") == 3
assert 3 * Q(".2") < 1
assert 7 * Q(".2") + Q(".02") < 4 * Q(".375")
assert 6 + 3 + Q(".3") < 10
assert 2 + 2 * Q("1.51") < 10
assert 9 * 2 + 10 == 28 and 2 * 28 * 2 == 112 and 56 * 10 == 560
print("PASS preliminary height and scaled radial bounds")

assert 10 + 2 * 20 == 50
assert Q(4, 3) * 50 < 67 and 20 + 50 == 70
assert 10 * 20 + 2 == 202 and Q(4, 3) + 26 < 6**2
assert 12**2 * 202**2 < Q(3, 4) * (4650 - 34 * 50 - Q(9, 8) * 67) ** 2
assert 50 * 70 + 250 * 9300 + 40 < 2500000
assert exp_high("1.52") < 5
assert (10 * 2500000 + 70) < 2 * 13000000
assert 2 * 13000000 + Q(1, 4) < 30000000
assert 112 * 10**76 < 2**260
assert 2 * 202 < 100**2 and 20 < 100
print("PASS scaled halving and final state margins")

assert 6 < 10 and 20 * 10**30 < exp_low(5) ** 36
cost = 122 * 10**11 + 1 + 2 + Q(1, 4) + 5 + 260 * 30000000 + Q(1, 4) + 100
assert cost < 123 * 10**11
assert Q(1, 4) * 10**14 > Q(3, 4) * 2201 + 2 * cost
assert 2202 + Q(8, 3) * cost < 4 * 10**13
print("PASS n*gamma >= 10^14, interval length and omitted zero count")
