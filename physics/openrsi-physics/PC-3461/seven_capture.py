"""Finite comparisons in SEVEN_CAPTURE.md. Run python3 -B seven_capture.py."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions.")

ell, lam = 10, 110
b = Q(5, 161)
alpha, beta = (4 + 2 * b) / 3, (2 + 4 * b) / 3
s, R = Q(".0182"), Q(".034")
H, T, q = Q(".983"), Q(".967"), Q(".92")
N0, C, weight = Q("4.84"), Q("7.14"), Q("2.38")
F = Q("1.58")
assert lam == ell * (ell + 1) and b == Q(10, 3 * lam - 8)

# Phase change, potential, and the simple root from SEVEN_PEAK.md.
assert 4 * weight * (Q(1, 12) + Q(".4") * b * s) < (q - s) ** 2
assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
assert weight < T * F**2
a2 = (Q("2.62") + q**2 + 2 * q * s) / H**2
assert a2 < Q("2.01") ** 2 * T**3
assert 2 * Q("2.01") ** 2 < 3 * Q("1.7") ** 2
assert Q("2.01") ** 2 < 3 * Q("1.2") ** 2
V = Q("11.5")
assert Q(35, 6) ** 2 * a2 < V**2 * T and V * s < Q("7.88") * R
den = Q(".95") - V * s * Q(".667")
assert den > 0
tau = Q("1.364") * V * Q(".95") / den
assert tau * s < 1
assert lam * tau < 20 * (lam - Q(8, 3) - tau * s)
assert 20 * s < lam * Q(".123841162713") * R
print("PASS order 7 geometry and spectral shift")

# Weighted endpoint integral.
u = b * s
assert u < Q(".001") and C * u**2 < 1
assert 2 + alpha + 2 * beta < 10 and 12 * u**2 < 10
assert 2 / u**2 < sum(Q(16**i, factorial(i)) for i in range(30))
assert 12 * u * 17 / H < Q(".12") and 12 * u / H < Q(".007")
assert Q("1.415") ** 2 > 2 and weight < Q("1.55") ** 2
assert Q(2, 3) * Q("1.55") + 4 * alpha < Q("6.45")
assert Q("1.55") * b + 2 * Q("1.415") * Q("6.45") / H + Q(".12") < 19
assert Q("7.3") * b + 2 * Q("1.415") * Q("14.6") * b / H + Q(".12") < Q("1.7")
assert 3 * 19 + 2 * Q("1.7") + C * b * u < 62
M = Q("1.13")
assert 62 * s < M * (1 - Q(".035") * s)
assert (19 + Q(".007") * M) * s < Q(".35")
assert Q(1, 2) - M / 6 > Q(".31") and 1 / (2 * (1 - M / 3)) < Q(".81")

# Entropy and derivative estimates.
E = C / Q(".31")
v, j, U = Q("3.5"), Q("4.9"), Q("4.5")
assert E < 2 * T * v**2 and E < T * j**2
assert E < Q("4.8") ** 2 and (Q("4.8") + C * u) ** 2 < Q("1.2") * T * U**2
assert 2 * U + 6 * s < 10 * H * T
assert N0 < 16**2 * b * H * T * Q(".65")
print("PASS endpoint, entropy, flux and derivative bounds")

# Inversion off the retained Legendre degrees.
assert C * u < Q(".01")
assert Q(".81") * (Q(2, 3) * F + 4 * alpha * v) < 17 * H
assert Q(".81") * (2 * F + 4 * alpha * v + Q("5.01") * beta * j) < 34 * H
assert 2 * 20 * U / (lam * H) + Q("1.2") * 10 < 14
assert 20 * F / H + Q("1.7") * 16 < 60
assert Q(49, 108) < Q(".674") ** 2
assert Q("1.3") ** 2 < Q(".412") ** 2 * ell
assert 2 * ell + 1 < Q("4.6") ** 2
assert alpha < Q(".411") * b * H * (lam - 2)
assert Q(".411") * (Q(".674") + Q("4.6") / (lam - 2) + Q(".412")) < Q(".47")
assert 2 * U == 9 and F**2 * (2 * ell + 5) < 9**2
assert Q(".674") * 34 < 23 and Q(".674") * 14 < 32
assert Q(".47") * 34 + Q(".412") * 17 < 23
assert Q(".47") * 14 + Q(".412") * 60 < 32
assert 9 + 32 * s < 17 * (1 - 23 * s)

# All remaining input radii.
for bound, factor in [
    (F, "1.185"),
    (Q(16, ell), "1.185"),
    (U, "2.775"),
    (10, "8.82"),
    (v, "3.8"),
    (j, "4.4"),
    (Q("1.7"), "1.085"),
    (Q("1.2"), ".77"),
    (C * u, ".121"),
]:
    assert bound * s < Q(factor) * R
assert (17 * s) ** 2 < ell * (Q("3.03") * R) ** 2
assert Q("3.03") < Q("3.15") and F * s < R
print("PASS supremum bounds and strict inclusion in the order 7 chart")
