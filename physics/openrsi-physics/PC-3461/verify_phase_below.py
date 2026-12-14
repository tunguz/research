"""Extra exact constant checks in PHASE_BELOW.md."""

from fractions import Fraction as Q
from math import factorial


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


l = Q(200)
b = Q(10, 3) / l**2
s = Q(".000018")
r = Q(".005")
assert sum(Q("6.4")**i / factorial(i) for i in range(25)) > 3 * l
u = Q("2.53")
assert u**2 > Q("6.4")
kap = Q("7.5") * b * s
assert Q("1.6") * s == Q(".0000288") < Q(".000029")
assert 8 + 3 * Q("1.6") <= 13 and 16 + 3 * Q("1.6") + kap <= 21
assert Q(35, 6) * Q("2.17") + Q(35, 4) * 9 * s < 13
assert 13 * s < Q("7.2") * r
assert Q("34.1") * u / l**2 < Q(".003")
print("PASS potential and index-shift bounds")

assert l * b * s * (38 + kap) < Q(".00007")
h = Q("1.0001")
assert 1 / (1 - Q("1.08") * s) < h
assert 1 / (1 - Q(".00007")) < h
assert h * (Q(2, 3) * Q("1.6") + Q("1.334") * 13 * 4) / 2 < 36
assert h * (2 * Q("1.6") + Q("1.334") * 13 * 4 + Q(".667") * 21 * 6) / 2 < 80
assert h * (2 * Q("1.08") * 8 + 80) + 3 * 18 < 300
assert 36 * h < 37
assert h * Q("1.005") * Q("34.1") * u * r * Q("1.6") / l + 6 * s < Q(".004")
print("PASS flux source estimates")

assert (2 * l + 1) < Q("1.42")**2 * l
assert Q("1.42") * 15 / l**2 < Q(".001")
assert Q(".401") * (Q(".75") + Q(".001") + Q("1.3") / 14) * 300 + Q("1.3") * 37 / 14 < 110
assert Q("1.6")**2 * (2 + 5 / l) < (Q("2.3") - Q(".0052"))**2
assert 16 < 14 * Q("2.3")
assert Q("2.3") / (1 - 225 * s) < Q("2.4")
for size, limit in [
    (2, "1.2"), ("2.4", "1.5"), (8, "3.2"), (18, "5.5"), (13, "3.6"),
    (21, "4"), (3, ".73"), (kap, ".01"),
]:
    assert Q(size) * s < Q(limit) * r
print("PASS all input rows for l >= 200 at both parities")

assert Q("7.5") * (2 + 1 / l) / (1 - b) < Q("15.1")
assert Q("15.1") * (1 + 3 * Q("1e-12"))**2 < 16
print("PASS simultaneous coverage block")
