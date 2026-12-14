"""Exact algebra and scalar margins of EFFECTIVE_AXIS.md."""

from fractions import Fraction as F
from math import factorial

import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions.")


def e(k):
    return F(10) ** k


# Coefficient algebra. z = gamma².
x, h, v, p, r, z = s.symbols("X h v p r z")
m = (1 + z) / 3
a, b = 2 * (1 - m), 2 * (1 - 2 * m)
k = 6 * m / (6 - 8 * m)
U = [x, -3 * x - h, 3 * x + 2 * h]
W = [6 * m, a, b]
A2 = sum(w * u * u / 2 for u, w in zip(U, W))
H1 = 2 * m * x + a * U[1]
y = x + 2 * h / 5
Z = p * p - 3 * p * v + 3 * v * v
assert s.expand(sum(w * u for u, w in zip(U, W)) + 2 * z * h) == 0
assert s.expand(A2.subs(z, 0) - 10 * y * y - 2 * h * h / 5) == 0
assert s.expand(H1.subs(z, 0) + 10 * y / 3) == 0
R1 = 6 * m * x + k * H1 + 3 * z * h
assert s.cancel(R1 + (k * a - 3 * z) * h) == 0
assert s.expand(Z - 3 * (v - p / 2) ** 2 - p * p / 4) == 0
assert s.expand(Z - (p - 3 * v / 2) ** 2 - 3 * v * v / 4) == 0
Bs = (A2.subs(z, 0) - 2 * z * h - Z) / 2 + s.Rational(3, 2) * (
    (v - 2 * p / 5) * v + y * (H1.subs(z, 0) - r * v / 2)
)
assert (
    s.expand(
        Bs
        + z * h
        - h * h / 5
        - s.Rational(9, 10) * v * p
        + p * p / 2
        + 3 * r * y * v / 4
    )
    == 0
)
assert s.expand(Z - 3 * (v - 2 * p / 5) ** 2 + 3 * v * p / 5 - 13 * p * p / 25) == 0
print("PASS field expansion, radial flux, and corrected velocity identities")

g = e(-16)
assert k.subs(z, g * g) < F(".61") and k.subs(z, 0) == F(".6")
assert F(".6") * a.subs(z, g * g) - 3 * g * g > F(".7")
assert F(".61") * a.subs(z, 0) < 1 and b.subs(z, g * g) > F(".5")
assert 4 * F(".61") ** 2 / 3 < 1
assert F(1, 8) + 6 + 512 * g * g * 7 + 12 * g * 3 < 7
assert 2000 / (1 + 2000 * g * g) > 2 * 128 * 7
assert 21 + 512 * g * g * 22 + 24 * g * 5 < 22 and 2 * 128 * 22 < 6000
assert 2 * 6000 + 64 < 13000
assert 1 - 4 * 115 * e(-4) - F("1.5") * 13000 * g * g > F(".95") and 115**2 > 13000
assert 2 * 6000 + 64 < 120**2 and 120 * g + 9000 * g * g < F(".04")
assert 2 * 3 * 15000 + 64 * e(-8) < e(5)
print("PASS axis layer, flux and radial comparisons")

weights = [F("2.01"), F("1.34"), F(".67")]
args = [2, 10, 14]
assert 1 / (1 - 14 * e(-4)) < F("1.02")
assert F(".17") * sum(w * t**3 for w, t in zip(weights, args)) < 3000
assert sum(F(abs(w.diff(z))) * t * t / 2 for w, t in zip(W, args)) < 3000
assert F(".51") * (4 + F("1.34") * 100) < 300
assert F(3000, 2) + 6 * 300 < e(4)
assert e(4) * (g * e(-4) + 400 * g) < 2
assert F(72, 1000) + F(".0032") + 768 * g < F(".5")
assert F("1.25") + 20 * F(64, 1000) < 9
assert 8 * 400 * e(-4) + 20 * 12 < 250
assert 15000 * e(4) + 12 * e(13) * g + 1 < F("1.6") * e(8)
assert 1 + F(1, 4) + F(1, 32) / (1 - F(1, 12)) < F("1.3")
assert (F("1.6") * e(8) + 9 * e(-4)) * F("1.3") < 3 * e(8)
assert 4 * 400 * e(4) + 6 * e(8) * e(-4) < 2 * e(7)
assert 600 * 6 * e(8) + 32 * 300000 * g < 4 * e(11)
assert 2 * F("1.1") * 4 * e(11) / F(".9") + 64 * g < e(12)
assert 2 * e(7) + 2 * 4 * e(11) * 13 * g < 3 * e(7)
assert sum(F(13) ** j / factorial(j) for j in range(23)) > 300000
assert 9 * e(6) + 8 * e(7) * e(-8) < e(7)
mom = [factorial(j) * 2 ** (j + 1) for j in range(4)]
assert mom[1] + mom[2] == 20 and mom[1] + 2 * mom[2] + mom[3] == 132
assert 3 * e(6) + 2 * e(8) * 20 < e(10) and 4 * e(7) + 2 * e(16) * 132 * g < e(8)
print("PASS virial inequalities and logarithmic moments to the axis")

assert 8 * e(9) + 64 * g * g < e(10)
assert 5 * e(4) + F(".61") * 2 * e(5) + 3 * e(13) * g * g < 2 * e(5)
assert 2 * 2 * e(5) * 2 * e(13) + 64 < e(19)
assert 5 * e(4) + 2 * 4 * e(9) * g + 3 * e(13) * g * g < e(5)
assert 2 * 2 * e(13) + e(5) * e(8) <= 5 * e(13)
assert 2 * (2 * 12 * e(19) * g + (34 + F(9, 8) * F(4, 3)) * 5 * e(13)) < 4 * e(15)
assert 10 * (50 * 7 * e(13) + 250 * 4 * e(15) + 4 * e(13)) + 5 * e(13) < 2 * e(19)
g = e(-320)
assert (e(4) * (1 + 4 * e(9)) * g + 6 * e(5)) * 2 * e(19) + 4 * 4 * e(9) * 2 * e(
    8
) < 2 * e(25)
assert 6 * 6 * e(8) + 64 * e(-4) < 4 * e(9)
assert e(4) * (1 + 7 * e(4)) * 4 * e(9) * e(-240) + 4 * 6 * e(8) * 7 * e(4) + 72 * e(
    9
) < e(20)
assert (6 * e(13) + e(16)) * e(26) < e(43)
V = h**2 * (1 - 2 * h / 15)
assert s.diff(V, h).expand() == 2 * h - 2 * h**2 / 5
assert V.subs(h, 5) == s.Rational(25, 3)
assert 2 * e(43) + e(42) + 2 * e(39) < e(45)
print("PASS central integral estimates and scalar energy comparison")

t, Y, Ys = s.symbols("t Y Ys", positive=True)
omega2 = s.Rational(10, 3)
y1 = s.sqrt(t / 2) * Y


def derivative(f):
    return s.diff(f, t) + s.diff(f, Y) * Ys - s.diff(f, Ys) * (Ys / t + omega2 * Y)


assert s.simplify(derivative(derivative(y1)) + (omega2 + 1 / (4 * t * t)) * y1) == 0
L1 = derivative(y1) ** 2 + (omega2 + 1 / (4 * t * t)) * y1**2
assert s.simplify(derivative(L1) + y1 * y1 / (2 * t**3)) == 0
assert 3 * F(10, 3) / 4 * (1 - F(10, 48)) ** 2 > 1
assert ((1 + F("1.83")) ** 2 + 1 + F(10, 3)) / 4 < 4
assert 4 * e(7) * 2 + 2 * e(24) < e(25)
assert 2 * e(25) * 3 * e(12) + e(39) + 100 * e(20) < e(40)
assert 2 * e(9) * e(40) + e(45) < e(60)
print("PASS regular oscillator normalization, endpoint and oval margins")
