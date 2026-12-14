"""Exact arithmetic for ELEVEN_CAPTURE.md. Run python3 -B eleven_capture.py."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions.")

ell = 14
lam = ell * (ell + 1)
b = Q(10, 3 * lam - 8)
alpha, beta = (4 + 2 * b) / 3, (2 + 4 * b) / 3
s = Q(".01071")
R = Q(".023")
H, T, q = Q(".989"), Q(".979"), Q(".94")
N0 = Q("5.041")
assert b < Q(".01608") and alpha < Q("1.3441") and beta < Q(".6882")

# Geometry and the real, bounded potential.
assert 10 * (Q(1, 12) + Q(".4") * b * s) < (q - s) ** 2
assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
a2 = (Q("2.65") + q**2 + 2 * q * s) / H**2
assert a2 < 4 * T**3
assert Q(2, 3) * 4 < Q("1.7") ** 2 and Q(4, 3) < Q("1.2") ** 2
vmax = Q("11.4")
assert Q(35, 6) ** 2 * a2 < vmax**2 * T and vmax * s < Q("7.75") * R
assert Q("2.5") < Q("1.6") ** 2 * T
den = Q(".95") - vmax * s * Q(".65")
assert den > 0
tau = Q("1.426") * vmax * Q(".95") / den
assert tau * s < Q(ell, 10)
assert lam * tau < 20 * (lam - Q(8, 3) - tau * s)
assert 20 * s < lam * Q(".059") * R
print("PASS geometry and eigenvalue shift")

# Bounds on the unscaled logarithms.
u = b * s
assert u < Q(".001") and 12 * u**2 < 10
assert 2 / u**2 < sum(Q(19**i, factorial(i)) for i in range(30))
assert 12 * u * 20 / H < Q(".05") and 12 * u / H < Q(".0022")
assert Q("1.415") ** 2 > 2
L = Q(2, 3) * Q("1.59") + 4 * alpha
assert L < Q("6.44")
assert Q("1.59") * b + 2 * Q("1.415") * Q("6.44") / H + Q(".05") < 19
assert Q("7.3") * b + 2 * Q("1.415") * Q("14.6") * b / H + Q(".05") < Q(".9")
assert 3 * 19 + 2 * Q(".9") + Q("7.5") * b * u < 59
M = Q(".64")
assert 59 * s < M * (1 - Q(".011") * s)
assert (19 + Q(".0022") * M) * s < Q(".21")
assert Q(1, 2) - M / 6 > Q(".39") and 1 / (2 * (1 - M / 3)) < M

# Entropy, second flux and differentiated F.
E = Q("7.5") / Q(".39")
assert E < 2 * T * Q("3.2") ** 2 and E < T * Q("4.5") ** 2
assert E < Q("4.4") ** 2 and (Q("4.4") + Q("7.5") * u) ** 2 < Q("1.2") * Q("4.1") ** 2
assert Q("4.1") ** 2 < T * Q("4.2") ** 2
assert 2 * Q("4.1") + 6 * s < 9 * H * T
assert N0 < 21**2 * b * H * T * Q(".79")
print("PASS endpoint integral, entropy and derivative estimates")

# Complementary inverses.
assert Q("7.5") * u < Q(".01")
F, v, j = Q("1.6"), Q("3.2"), Q("4.5")
assert M * (Q(2, 3) * F + 4 * alpha * v) < 12 * H
assert M * (2 * F + 4 * alpha * v + Q("5.01") * beta * j) < 24 * H
assert 2 * 20 * Q("4.2") / (lam * H) + Q("1.2") * 9 < 12
assert 20 * F / H + Q("1.7") * 21 < 69
assert alpha < Q(".41") * b * H * (lam - 2)
assert Q("1.3") ** 2 < Q(".35") ** 2 * ell
assert 2 * ell + 1 < Q("5.4") ** 2
assert Q(".41") * (Q(".75") + Q("5.4") / (lam - 2) + Q(".35")) < Q(".47")
assert F**2 * (2 * ell + 5) < 10**2
assert Q(".47") * 24 + Q(".35") * 12 < 18
assert Q(".47") * 12 + Q(".35") * 69 < 30
assert 10 + 30 * s < 13 * (1 - 18 * s)

# The full set of chart inputs.
for bound, factor in [
    (F, "1.17"),
    (Q(21, ell), "1.17"),
    (Q("4.2"), "3"),
    (9, "7"),
    (v, "3.65"),
    (j, "4.25"),
    (Q("1.7"), "1.06"),
    (Q("1.2"), ".75"),
    (Q("7.5") * u, ".046"),
]:
    assert bound * s < Q(factor) * R
assert (13 * s) ** 2 < ell * (Q("2.1") * R) ** 2
print("PASS both sup norms and all order-11 chart rows")
