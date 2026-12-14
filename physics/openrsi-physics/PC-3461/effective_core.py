"""Rational constants in EFFECTIVE_CORE.md. No profile sampling."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Threshold, in units of epsilon^-4.
assert 22 * 10**26 > 21 * 10**8 * 10**18
assert Q(3, 4) * (10**28 - 2201) > 44 * 10**26
assert 2202 + Q(4, 3) * 44 * 10**26 < 6 * 10**27
assert 3 + 2 == 5 and Q(4, 3) * 5 < 7 and 4 * 5 == 20
assert 2 * (26 + 34 * 5 + Q(9, 8) * 7) < 408
assert 2 * 408 + Q(9, 2) * 7 < 848
assert (13**2 - 1) ** 2 > 4 * 7 * 848
assert 50 * 11 + 250 * 408 + 12 < 103000
assert (75**2 - 1) ** 2 > 4 * 7 * 1030000
print("PASS core size, integral and uniform estimates")

# delta=10^-9 epsilon^2. Use sqrt(delta) < epsilon/31000.
assert 31000**2 < 10**9
assert Q(226, 31000) < Q(".01")
assert Q(3, 2) * 75 / 31000 < Q(".0037")
for x, y in ((Q(".0037"), Q(".004")), (Q(".00185"), Q(".002"))):
    assert x / (1 - x) < y
assert 2 + Q(9, 2) * 75**2 + 2 * 226**2 < 130000
assert 2 * Q("1.004") * 130000 / 10**9 < Q(".0003")
assert 3 * Q(".002") + Q("1.002") * Q(3, 2) * 13 / 31000 < Q(".007")
assert Q(".007") + Q(1, 31000) < Q(".008")
assert Q(".004") * Q("1.42") + Q(".018") < Q(".024")
assert Q(".018") ** 2 > Q(".0003")
assert Q(".03") ** 2 * Q(".996") > Q(".0003")
assert Q(".007") + Q(".024") + 2 * Q(".03") < Q(".10")
assert Q(".007") + 2 * Q(".024") + 2 * Q("1.42") * Q(".002") < Q(".10")
print("PASS uniform Riccati comparison including the coalescing roots")
