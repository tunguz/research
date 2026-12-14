"""Arithmetic and symbolic identities for ANGULAR_SWEEP.md. Requires SymPy."""

from fractions import Fraction as F
from math import comb, factorial

import sympy as sp


if not __debug__:
    raise RuntimeError("Run without -O for the exact checks.")


def threshold(n):
    b = F(10, 3 * (n + 3) * (n + 4) - 8)
    m = (1 - b) / 3
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def exclusions():
    for n, k in [(12, ".0438633"), (18, ".04388705"), (200, ".043895589")]:
        assert (1 - F("1e-40")) * threshold(n) > F(k)
    b = F(".0141")
    assert F(10, 3 * 15 * 16 - 8) < b
    assert F(10, 3 * 201 * 202 - 8) > F(".00008") > 10 * F("1e-6")
    B = sp.symbols("B")
    m = (1 - B) / 3
    a = 2 * m / (3 * (1 - m)) + 2 * m / (3 * (1 - 2 * m))
    denom = (B + 2) * (2 * B + 1)
    assert sp.cancel((1 - a) * denom - B * (4 * B + 5)) == 0
    slack = (sp.Rational(5, 2) * B - 3 * B**2 - (1 - a)) * denom / B**2
    assert sp.cancel(slack - (sp.Rational(5, 2) - 10 * B - 6 * B**2)) == 0
    assert F("2.5") - 10 * b - 6 * b**2 > 0
    assert F(14, 10) < 3 * 3
    assert 2 * F(".69") * F("1e-6") < 4 * (1 - b) / (3 * F("1.35"))

    # Large-order replay, changed inputs only.
    b = F(10, 3 * 200**2)
    z = F("2.501")
    h = F("1.28")
    assert (1 + F(".3") * h * F("2.01")) * z < F("4.44")
    assert (F(".3") * h * 4 * (2 + b / 4) * z) ** 2 * F("1.011") < F("7.8") ** 2
    assert (h / 4 + F(".6") * h) ** 2 * z < F("1.73") ** 2
    assert F("3.01") * z < F("2.75") ** 2 and z < F("1.6") ** 2
    assert 4 * z * F(".084") < F(".92") ** 2
    assert (2 + b) * z < F("5.03")
    assert 3 * z < F("2.75") ** 2
    assert 3 * F("1.6") + 3 * z * b * F(".155") / 2 + F("2.75") < 8
    assert F("1.334") * (3 * z + F("3.01") * z / 2) < F("15.1")
    assert z + F(".3") * F("10.06") < 6 and z / F(".85") < 3
    print("PASS perturbed logarithmic budgets and length thresholds")


def fluxes():
    assert F("2.501") * 3 / (1 - F(".0141")) < F("2.8") ** 2
    assert F("7.501") < F("2.75") ** 2 and 2 * F("7.501") < 4**2
    assert F("2.75") + (4 + 3 * F("1.6") + 1) / 2 < 8
    assert 3 * F("1.6") + 2 * 8 + 1 < 22 and 3 * F("1.6") + 8 < 13
    assert F("2.8") * F(2, 3) + F("1.35") * 9 < 15
    assert 2 * F("2.8") + F("1.35") * 9 + F(".69") * 23 < 35
    assert (3 * 15 + 2 * 35) / F(".99") < 120
    assert 2 * sum(comb(6, i) * factorial(i) * 2 ** (i + 1) for i in range(7)) < 10**6
    assert 22 * 10**3 * 200**3 * F("1e-19") ** 2 < 1
    assert (1 + 2 * F(".03") / F(".99")) / F(".99") < F("1.2")
    assert F("1.6") + F("1.2") * 15 * F(".3") < 8
    assert 13 + F("1.2") * 35 * F(".3") < 26
    print("PASS mean-to-graph-norm estimates")


def affine_mode():
    a, X, E = sp.symbols("a X E")
    q = 2 * a / (1 + a**2)
    x = (X + a) / (1 + a * X)
    p = sp.diff(x, X)
    t = 1 - q * x
    A = 1 - X**2
    assert sp.cancel(1 - x**2 - p * A) == 0
    assert sp.cancel(p / t - (1 + a**2) / (1 - a**2 * X**2)) == 0
    h = sp.Rational(3, 2) * sp.diff(p, X) / p + 2 * sp.diff(t, X) / t
    u = -2 * a / (1 - a * X) - 5 * a / (1 + a * X)
    assert sp.cancel(h - u) == 0
    V = (E - sp.Rational(28, 3)) * (p / t - 1) + 28 * q * x * p / t
    V += 8 * X * u - A * (sp.diff(u, X) + u**2)
    target = E * a**2 * (1 + X**2) / (1 - a**2 * X**2)
    target -= 8 * a**2 * (a**2 * X**4 + a**2 * X**2 - 4 * X**2 + 2) / (
        3 * (1 - a**2 * X**2) ** 2
    )
    assert sp.cancel(V - target) == 0
    # |q| <= 2 r1 / b, |a| <= |q|. Use 1/b <= 0.3 lambda.
    assert 2 * F("1e-11") * F(".3") / 15 < F(".01")
    assert 5 * F("1e-11") * F(".3") * F(16, 15) < 1
    assert 2 * F("1.01") / F(".99") + 8 * 7 / (3 * 240 * F(".99")**2) < 4
    assert 4 * F(16, 15) * (2 * F("1e-11") * F(".3")) ** 2 < F(15, 4)
    assert 8 * F("1.01") * 240 / (240 - F(8, 3)) < 10
    print("PASS exact even Möbius potential for all affine tilts")


def chart():
    r = F("1e-5")  # lambda * l * r0
    c = F("1e-6")  # r1 / r0
    u = 8**2 + 3 * 8 * 6 + 3 * 6**2
    assert 20 * u == 6320
    assert 2 * F("1.04") * (6**2 + F("1.35") * 26**2) < 2100
    assert F("1.35") * 6320 + F(2100, 16) + 2 * 9 * 12 * 6 < 10000
    assert (6320 + 10000) * r / 15 < F(".1") and 10000 * r == F(".1")
    assert 62 * r / (240 * 15 * F("1e-4")) < 1
    assert 2 * 10**4 * F(240, 234) + F(".5") < 21000
    assert 21000 * 16 * c < F(".34")
    assert 36 / (2 * F(".45") ** 2) < 100
    assert 10 * F(16, 15) + F("1.04") / 2 < 12
    assert 10 * F(16, 15) * u / 4 < 860
    small = F(16, 15) * r
    assert 10000 + 2 * 9 * 2 * 6 < 11000
    assert F("1.35") * 860 + 2100 + 2 * (12 * 6**2 + 9 * 11000 * 6 * small) < 5000
    assert 36 * r < F(".01") and (11000 + 5000) / F(".99") < 30000
    assert 5000 + 36 * 30000 * small < 6000
    assert 96000 * F(240, 234) / F(".66") < 160000
    assert 3 * 12**2 + 2 * (16 + 3 * 12)**2 + (300 + 3 * 12 + 2 * 16)**2 < 200000
    assert 25 * (100 * F(".3") + 160000 / r) + 200000 < 10**12
    # Quadratic cross term in normalized variables, all l >= 15.
    assert F(31, 15**2) < F(1, 4)
    ratio = F("1e-7")
    assert 10**12 * ratio**2 * (4 - 3 * ratio) / (1 - ratio)**2 < F(".05")
    assert (ratio * r * c)**2 / 10**8 == F("1e-44")
    print("PASS chart constants, radial derivative, width = 1e-44 / (lambda*l)^2")
    assert 500 * r * c * F(".3") / 15 < F(".001")
    assert (3 * 144 + 13) / F(".999") < 500
    q = 2 * ratio / F(".99")
    assert 2 * 10**12 * q**4 / ((1 - q) * ratio**2) < F(".34")
    print("PASS ratio chart and strict Hessian for the signed count table")


if __name__ == "__main__":
    exclusions()
    fluxes()
    affine_mode()
    chart()
