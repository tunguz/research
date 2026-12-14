"""Rational checks of all numerical margins in EFFECTIVE_BAND.md."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")


def exp_low(t):
    return sum(Q(t) ** j / factorial(j) for j in range(40))


assert exp_low(5) > 100 and 8 * 101**2 < 9 * 99**2
assert 4 * 13 < 8**2 and Q(4, 3) * 13 < 5**2
assert exp_low(2) > 7 and exp_low(22) > 10**8
assert 2 * (1 - 1 / exp_low(26)) > Q(26, 14)
assert Q(".04") ** 2 + Q("1.5") * Q(".04") < Q(1, 14)
assert Q(14, 10**8) + 52 / exp_low(16) < Q(1, 10**5)
assert Q(".001") * (Q(".05") - Q(".001") * 25) > Q(1, 10**5)
assert 4 * (6 * (1 - Q(1, 10**5)) - 4) > Q("2.82") ** 2
assert 35 * Q("2.67") ** 2 > 15 * 16
assert Q(4, 3) * (10 + 4 * 401) + 6 + 2 < 2200
print("PASS removal of the axis and low-U pieces")
assert 200 * Q(3, 2) + 28 == 328 and 200 * 3 + 328 == 928
assert Q(4, 3) * 328 < 438 and 4 * 328 == 1312
assert (Q(34, 13) - 2) ** 2 > Q(1, 3)
assert 2 * (208 + 34 * 328 + Q(9, 8) * 438) < 24000
assert exp_low(3) > 13 and exp_low("1.2") > 3
assert 9 * (5 + 50) < 2 * 250 and 19 * 5 <= 100 and 2 * 50 <= 100
for g in (Q(".29"), Q(".7")):
    assert 2 * g - 2 + 1 / (56 * g**3) < Q("-.5")
assert 2 * (6 * Q(".29") - 2) + Q(".5") < 0
assert 2 * 4 + Q(".5") < min(50 * (6 * Q(".7") - 4), Q(250, 4))
assert 50 * 928 + 250 * 24000 + 12 + 600 < 6100000
assert Q(8, 9) * 6100000 < 5500000
assert 4 * (36 * 5500000 + 2 * (9 + 6)) < 800000000
assert 200 * 6100000 + 438 + 1312 + 800000000 < 2100000000
print("PASS uniform integral bounds")
assert 2201 + Q(4, 3) * (1 + 200 * 2100000000) < 6 * 10**11
assert Q(22, 7) * 2202 < 7000 and Q("1.3") ** 2 < Q(15, 8)
assert 2350**2 > 5500000 and 28300**2 > 800000000
assert Q(35, 2) * 2350 + Q(35, 16) * 28300 < 80000 * Q("1.3")
print("PASS long passage and phase bounds at all angular constants")
