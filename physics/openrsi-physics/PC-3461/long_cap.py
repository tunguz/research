"""Exact identities and selected margins of LONG_CAP.md. Requires SymPy."""

from fractions import Fraction as F
from math import factorial

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def p(n):
    return F(10) ** n


def lower(x):
    """Lower bound for exp(x) at positive x."""
    return sum(F(x) ** i / factorial(i) for i in range(151))


def zero(x):
    assert sp.cancel(x) == 0, x


def initial():
    x, h, chi = sp.symbols("x h chi")
    m = (1 + chi) / 3
    g = m * sp.exp(x)
    pp = 2 * m * (1 - m) * sp.exp(-2 * x - h)
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    lam = K / (2 * g * pp) - 2 * (1 - g) * (pp - g)
    base = {x: 0, h: 0}
    zero(lam.subs(base))
    dz = sp.diff(lam, x).subs(base)
    zero(dz.subs(chi, 0) - sp.Rational(50, 27))
    # Taylor coefficient of the inward height at the affine double end.
    gD = 1 - 2 * m
    pD = (1 - m) ** 2
    b = (2 * m**3 * (1 - m)) / (gD**2 * pD)
    zero(b.subs(chi, 0) - 1)
    zero(sp.diff(b, chi).subs(chi, 0) - sp.Rational(15, 2))
    # Deficit polynomial for the homogeneous thresholds.
    diag = 1 - 729 * K / 32
    zero(diag - chi**2 * (15 + 7 * chi - 9 * chi**2 - 3 * chi**3 + 2 * chi**4) / 4)
    assert (7 + 9 + 3 + 2) * F(".01") < 15 - 12
    assert 5 * 4**2 < 3 * p(15) ** 4
    print("PASS axis jet, double-end height and strict resonance comparison")


def corrected():
    d, f, u, G, P, V, N, R, q, delta, rho = sp.symbols("d f u G P V N R q delta rho")
    j = f + 2 * u / 5
    om2 = sp.Rational(10, 3)
    m = (1 + d**2) / 3
    a, b = 2 * (1 - m), 2 * (1 - 2 * m)
    lin = 6 * m * f + a * (-3 * f - u) + b * (3 * f + 2 * u)
    quad = (6 * m * f**2 + a * (3 * f + u) ** 2 + b * (3 * f + 2 * u) ** 2) / 2
    zero(lin + 2 * d**2 * u)
    zero(quad.subs(d, 0) - 10 * j**2 - 2 * u**2 / 5)
    zero((2 * m * f + a * (-3 * f - u)).subs(d, 0) + om2 * j)
    ut = -P
    jt = V / d + 2 * ut / 5
    Vt = (-om2 * j + d * d * N) / d - R * V / 2
    qt = q * R / 2
    qtt = (1 + f + rho) * q
    Pt = (
        -2 * u
        + 10 * j**2
        + 2 * u**2 / 5
        + delta
        - 3 * V**2
        + 3 * d * P * V
        - d**2 * P**2
    ) / 2
    Qbt = qtt + 3 * d * (Vt * q + V * qt) / 10
    Pbt = Pt + 3 * d * (jt * V + j * Vt) / 2
    zero(Qbt - q * (1 - 2 * u / 5 + rho + 3 * d**2 * N / 10))
    err = (
        delta / 2
        + 9 * d * P * V / 10
        - d**2 * P**2 / 2
        + 3 * d**2 * j * N / 2
        - 3 * d * R * j * V / 4
    )
    zero(Pbt + u - u**2 / 5 - err)
    # Conjugate the damped oscillator by sqrt(q), k = q'/(2q).
    k, kt = sp.symbols("k kt")
    jtt = Vt / d - 2 * Pt / 5
    a2 = jtt + 2 * k * jt + (kt + k**2) * j + om2 * j / d**2
    zero(a2.subs(R, 4 * k) - (kt + k**2) * j - N + 2 * (Pt + 2 * k * P) / 5)
    print("PASS corrected velocity, radial derivative and conjugated oscillator")


def pulse():
    x = sp.symbols("x")
    u = sp.Rational(15, 2) * (1 - x * x)
    y = x * (1 - x * x)

    def dot(z):
        return sp.diff(z, x) * (1 - x * x) / 2

    c = 1 - 2 * u / 5
    zero(dot(u) + 15 * y / 2)
    zero(dot(dot(u)) - u + u * u / 5)
    zero(dot(dot(y)) - c * y)
    zero(dot(dot(dot(y))) - c * dot(y) - 3 * y * y)
    # Elementary errors at B, in z=exp(-B).
    z = sp.symbols("z")

    def numerator_sum(v):
        w = sp.cancel((v / z**2).subs(x, (1 - z) / (1 + z)))
        num, den = w.as_numer_denom()
        assert den.subs(z, 0) == 1 and all(a >= 0 for a in sp.Poly(den, z).all_coeffs())
        return sum(abs(a) for a in sp.Poly(num, z).all_coeffs())

    assert numerator_sum(y + dot(y)) + numerator_sum(dot(y) + dot(dot(y))) <= 200
    # Wronskian and transfer to the radial chart.
    assert 200 * 3**12 / lower(20) ** 10 < F(".001")
    assert F(".8") * F(".499") / 3 / 16 > F(1, 200)
    assert 30 / lower(18) ** 11 < 4 * p(-85)
    assert 6 * (2 * 145 * p(-84)) ** 2 < 6 * p(-162)
    assert 6 * (7 * 20 + 2) * p(-84) < p(-72)
    assert F(".01") < F(".11") ** 2 and F(".1") ** 2 * F(74, 75) > F(".3") ** 4
    print("PASS pulse, terminal radial derivative, middle height and oval separation")


def margins():
    B, I, H = 200, 10**9, 10**7
    b = 10**8
    # Exponents of e. Use 10^j < e^(3j) throughout.
    assert 4 * 10**13 - 10 > 3 * 10**13
    assert 10**16 // 4 - 60 * 3 > 10**13
    assert 10**13 > 4 * 10**12 + 30
    assert 10**16 // 4 - (130 + 50 + 100) * I - 30 > 10**13
    assert 10**12 - 120 * I - 10 > 10**11
    assert F(".9") * I == I - b
    assert I - 3 * F(b, 2) - 40 > F(".8") * I
    assert 2 * I - 3 * F(I - b, 2) + 100 < F(".7") * I
    assert 2 * I - (I - b) + 100 < F("1.12") * I
    assert F(".9") * I / 2 - 50 > F(".44") * I
    assert (
        max(F("1.12") - 2 * F(".44"), F(".7") - F(".44")) * I + 3 * 90 + 10
        < F(".4") * I
    )
    assert b - 3 * (B + 2 * H) - 60 > 0
    assert 2 * 120 * B + 200 < 80000 and 200000 - 80000 > 110000
    assert 500000 + 101000 < H // 2
    assert 210000 + 3 * 111 < H // 2
    assert 300000 + 150 + 3 * 10 + 10 < H // 2
    assert 300 * I + 300000 + 20 < 10**14
    assert 6 * F(".001") / (1 - 6 * F(".001")) < F(".01")
    assert F(".0005") - p(-5) > (F(".02") + F(".01") / 30) ** 2
    assert (F(".02") / 4 - F(".001") / 30) ** 2 > p(-5)
    assert F(3, 8) * p(-5) > p(-8)
    assert 25 * 10**8 * 2 < lower(10) ** 3
    assert 8 * p(11) < lower(10) ** 9
    assert 3 * 38 + 3 * 8 + 3 < H // 2
    print("PASS derivative margins, length losses and central quadratic lower bound")


if __name__ == "__main__":
    initial()
    corrected()
    pulse()
    margins()
