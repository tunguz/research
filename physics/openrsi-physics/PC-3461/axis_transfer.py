"""Check exact identities and margins in AXIS_TRANSFER.md. Requires SymPy."""

from fractions import Fraction as F
from math import factorial
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def p(k):
    return F(10) ** k


def exp_low(x):
    return sum(F(x) ** i / factorial(i) for i in range(101))


gamma = p(-320)
sg = p(-160)
assert sg**2 == gamma
pi = F(22, 7)
# The exact Liouville potential and the reference frequency.
m, G, r, q, z, w, d = sp.symbols("m G r q z w d")
omega2 = (25 - 35 * m) / 4
V = sp.Rational(35, 2) * G - sp.Rational(5, 2) - sp.Rational(35, 16) * r**2
assert sp.expand(V.subs({G: m, r**2: 4 * (3 * m - 1)}) - omega2) == 0
# Y = q^(7/2) W, d = W_s. W_ss = (6-28 G) W - (7/2) r W_s.
d2 = (6 - 28 * G) * w - 7 * r * d / 2
rs = 6 * G - 2 - r**2 / 2
assert sp.expand(d2 + 7 * r * d / 2 + (7 * rs / 4 + 49 * r**2 / 16 + V) * w) == 0
assert F(18, 10) ** 2 < F(10, 3) - 35 * gamma**2 / 12 < F(183, 100) ** 2
assert F(3141, 1000) * 1000 / F("1.83") - 100 * gamma > 1700
# Corrected flux coefficient and the two pulse equations.
u = sp.symbols("u")
m0 = (1 + z) / 3
k = 6 * m0 / (6 - 8 * m0)
c = sp.cancel((k * 2 * (1 - m0) - 3 * z) / 2)
assert sp.cancel(c.subs(z, 0) - sp.Rational(2, 5)) == 0
assert (
    sp.cancel(
        (c - sp.Rational(2, 5)) / z - (10 * z - sp.Rational(49, 5)) / (10 - 8 * z)
    )
    == 0
)


def dot(y):
    return sp.diff(y, u) * (1 - u**2) / 2


D = sp.Rational(15, 2) * (1 - u**2)
Y = u * (1 - u**2)
assert sp.expand(dot(dot(D)) - D + D**2 / 5) == 0
assert sp.expand(dot(D) ** 2 - D**2 * (1 - 2 * D / 15)) == 0
assert sp.expand(dot(dot(Y)) - (1 - 3 * (1 - u**2)) * Y) == 0
assert dot(Y).subs(u, 0) == sp.Rational(1, 2)
# Axis polynomial first variation for x = X, h = h.
x, h = sp.symbols("x h")
g = m0 * sp.exp(x)
L = 2 * (1 - m0) * sp.exp(-3 * x - h)
H = 2 * g + L - 2
A = 6 * g + L + 2 * (1 - 2 * m0) * sp.exp(3 * x + 2 * h) - 4
J = g * (H**2 + ((2 - 4 * g - 3 * L) * H + L * A) / 2)
assert sp.diff(J, x).subs({x: 0, h: 0, z: 0}) == sp.Rational(50, 27)
print("PASS mode potential, corrected coefficient, pulse equations and jet variation")
# Uniform integrated errors and phase.
assert (p(15) - F(".0002")) / pi - gamma > p(14)
assert 202 * 112 * 2 < (400 - 112) ** 2
assert 1 / F(".71") ** 2 < 2
assert 4 * p(13) * (p(10) + p(8) * sg) + (6 * p(7) + 1) * 400 * sg / F(".29") < p(26)
assert (F(35, 2) + F(35, 16) * 12) * p(26) + F(35, 16) * (
    4 * p(5) + 8 * F(".0001")
) * sg < p(29)
assert 2 * 9 * F(35, 16) < 40
assert 4 * pi + 40 + p(29) * sg + 4 < 100
assert 40 / p(32) + p(29) * sg < p(-30)
assert 100 * p(11) * gamma * sg < p(-440)
assert F(4, 3) * 4 / 8 == F(2, 3)
a = 3 * p(-440) / 16 / F(".75")
assert a + (4 * a + 3 * p(-440)) / 8 < p(-438)
assert F(35, 4) + p(-440) * p(32) < 10
assert 3 * p(-438) * 3**10 + 2 * p(-440) * p(32) * 10 * 3**20 < p(-390)
assert p(-390) * 3**10 + p(-30) < p(-28)
print("PASS integrated errors, elapsed time, and normalized mode matching")
# Slow radial error and minimum.
assert 4 * (4 * p(10)) ** 2 < p(23)
assert p(24) * gamma < p(-290)
assert 6 * p(26) * sg * gamma < p(-400)
assert F(1, 2) * 25 > pi**2
assert F(2, 5) ** 2 < 1 - F(4, 5)
emin = exp_low(20)
assert 8 / emin**16 + 3 * p(26) * sg < p(-132)
assert p(45) * sg + p(-264) < 2 * p(-115)
assert (p(-56) - 32 * sg - p(21) * sg) ** 2 > 2 * p(-115)
assert 2 * F("7.51") / 5 - 1 < F("2.1") < F("1.5") ** 2
assert (2 * p(-56) + 2 * p(26) * sg) * F("2.72") ** 32 < p(-41)
assert 4 * p(-41) < p(-40)
print("PASS corrected radial error, central height suppression and pulse approximation")
# Radial comparison up to 20 and the final slope margin.
assert emin > 3
assert F(800, 3) * p(-39) * F("2.72") ** 60 < p(-9)
assert 100 * gamma + p(-400) + p(-390) + 3 / emin + 1 / (emin - 1) + p(-9) / (
    1 - p(-9)
) < p(-8)
assert 30 / emin + p(-40) < F(".01")
assert exp_low(10) ** 8 > 100 * F("2.72") ** 20
assert F(50, 27) * 4 + p(5) * sg < 8
assert 8 / exp_low(74) + p(5) * sg < p(-29)
assert (12 * p(-58) + p(40) * p(-80)) ** 2 + 2 * p(-115) < p(-78)
assert F(13, 15) * p(-76) > p(-78) and F(2, 15) * p(-75) > p(-78)
print("PASS slope bound A_n - log(16) + 10^-8 and larger-axis jet restrictions")
# The height-dependent incoming penalty.
b = sp.symbols("b")
assert (
    sp.cancel(
        sp.Rational(15, 2) * b * (1 - b * b) * (1 + b) / (120 * (1 - b))
        - b * (1 + b) ** 2 / 16
    )
    == 0
)
assert p(-39) * F("2.72") ** 40 < p(-20)
den = (1 + 1 / emin) ** 3 / ((1 - p(-9)) * (1 - 1 / emin) * (1 - p(-300)))
assert (den - 1) / 16 + den * (F("1.5") / emin + p(-18)) / 4 < 2 * p(-9)
assert F(13, 15) < F(".931") ** 2 and F(".931") * (1 + F(".931")) ** 2 / 64 < F(".055")
print("PASS incoming pulse coefficient and height-dependent slope restriction")
