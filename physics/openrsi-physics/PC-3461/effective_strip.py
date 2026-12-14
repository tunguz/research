"""Rational inequalities used in EFFECTIVE_STRIP.md."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Use assertions.")


def exp_lower(x):
    return sum(Q(x) ** i / factorial(i) for i in range(150))


N = 10**15
M = 10**220
poly = [Q(1)]
for coef in (1, 1, 1, -Q(1, 2), -Q(1, 2), -2):
    poly = [x + coef * y for x, y in zip(poly + [Q(0)], [Q(0)] + poly)]
assert poly[:3] == [1, 0, -Q(15, 4)]
tail = sum(abs(c) / 2 ** (i - 2) for i, c in enumerate(poly) if i > 2)
assert 2 < Q(15, 4) - tail < Q(15, 4) + tail < 6
assert N**2 > 2 * 4 and 2 * 2**2 > 6
print("PASS strict seed comparison and continuation range")

assert Q(1, 2) * (1 - Q(1, 6)) > Q(".4") > 1 / exp_lower(1)
assert 1 + Q(3, 2) * (4 + 802) < 1300
assert 1300 + Q(3, 2) * (122 * 10**11 + 1) + 3 * (123 * 10**11) + 1 < 6 * 10**13
assert Q("3.15") * Q(".6") < 6 * (1 - Q("1e-5")) - 4
assert exp_lower(4) > 13
assert (
    1300 + Q(3, 2) * (122 * 10**11 + 1) + 8 + Q(9, 4) * (123 * 10**11) + 1 < 6 * 10**13
)
assert (123 * 10**11) ** 9 < M**4
assert Q(22, 7) * (4 * 10**13 + 30) + 20 < 13 * 10**13
assert 16 * 10**13 + 5 < 2 * 10**14 and 3000 + Q(1, 10) < 4000
assert Q("1.5") - Q(2 * 10**14, N) - Q(4000, 50000) > Q(1, 3)
print("PASS uniform incoming scale losses and two long segments")

assert exp_lower(72) > 4 * 10**30
assert (96 + 2) * Q(22, 7) < 1200
assert Q("1.3") ** 2 < Q(15, 8) and Q("1.8") ** 2 < Q(15, 8) * 2
assert Q(2400) / Q("1.3") < 2000
assert 6 + 1 + Q(22, 7) < 12
assert (10**14 - 2000) // 2 > 100 and 3000 // 2 > 1000
assert 100 - Q(12) / Q("1.8") > 80
assert Q(24) / Q("1.8") + 2 < 20 and 20 < 10**14
print("PASS cap lift, length inversion and coverage margins")

assert 10**11 * 4 < 10**12
assert Q(1, 30000) - Q(1, M**482) > Q(3, 10**6)
assert 20 * Q(1, 10**30) * 10**10 < Q("1e-15")
assert 30 + 90 < 140
assert 2 * Q(M**145, M**500) < Q(1, 10**8 * M)
assert Q(".9") * Q("1e-6") > Q("1e-8")
print("PASS strict slope derivative and one profile per sign and ratio")
