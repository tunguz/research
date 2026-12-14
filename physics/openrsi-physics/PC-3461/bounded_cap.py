"""Exact identities and scalar margins in BOUNDED_CAP.md. Requires SymPy."""

from fractions import Fraction as F

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def zero(x):
    assert sp.cancel(x) == 0, x


def deficit():
    x = sp.symbols("x")
    m = (1 + x) / 3
    poly = 1 - 729 * 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) / 32
    zero(poly - x**2 * (15 + 7 * x - 9 * x**2 - 3 * x**3 + 2 * x**4) / 4)
    # |x| <= 10^-12. Use 0 <= -log(1-z)-z <= z² when 0 <= z <= 1/2.
    e = F(1, 10**12)
    assert (7 + 9 + 3 + 2) * e / 4 + 25 * e**2 < 100 * e
    assert (F(15, 4) + 100 * e) * (1 + F(1, 10**6)) ** 2 < F(15, 4) - 100 * e + F(
        1, 10**5
    )
    # n^2 b_n and length gap below the explicit cap.
    assert F(10) / (3 + 21 * e + 28 * e**2) > F(10, 3) * (1 - F(1, 10**9))
    assert (1 + F(1, 10**6)) * (1 - F(1, 10**9)) > (1 + F(1, 10**7)) ** 2
    assert 3 * F(1, 10**7) - 100 * e > F(1, 10**7)
    assert 3 * F(22, 7) / 10 + 100 * e < 1
    assert F(22, 7) * 10**15 + 100 * e < 4 * 10**15
    # j = 10^(N/2) > 2 e^N since (10/9)^(N/2) > 2 and e < 3.
    assert F(10, 9) ** 9 > 2
    assert 10**30 // 2 > 9 * 50 and 2**50 > 10**15
    assert F(10, 3) / 4 == F(5, 6)
    assert (F(15, 4) + 100 * e) * F(5, 6) ** 2 < F(15, 4) - 100 * e
    print("PASS deficit polynomial, midpoint length gap and uniform strip cutoff")


def equations():
    u, y, z, c, nu, dnu = sp.symbols("u y z c nu dnu")
    x = 1 - 2 * u / 5
    zero((-2 * (u - u**2 / 5) / 5) - (x**2 - 1) / 2)
    # w=dx/dnu for a pure initial-speed variation, v=dy/dnu.
    w = 8 * c * nu * dnu * y / 5
    zero((8 * c * nu * dnu / 5) / 2 - 4 * c * nu * dnu / 5)
    zero(y * (x * z + w * y) - x * y * z - w * y * y)
    # Reflection matching: differentiating the radial ratio with the
    # relative scale retained on the right half.
    a, b, r, t, da, db, dr, dt = sp.symbols("a b r t da db dr dt")

    def vary(f):
        return sum(sp.diff(f, j) * dj for j, dj in zip((a, b, r, t), (da, db, dr, dt)))

    ratio = b / a + t / r
    zero(vary(b + (a / r) * t) - da * ratio - a * vary(ratio))
    # Mode angular and radial leading terms in the oscillator norm.
    g, h = sp.symbols("g h")
    om = sp.sqrt(sp.Rational(10, 3))
    zero(g * om * h - h * 10 * g / (3 * om))
    zero((h * om * h + g * 10 * g / (3 * om)) / (g**2 + h**2) - om)
    print("PASS limiting speed variation, cubic Wronskian and midpoint scale")


def period():
    v, w = sp.symbols("v w")
    f = v * sp.sqrt(1 - v / 3)
    fp = sp.diff(f, v)
    fpp = sp.diff(fp, v)
    fppp = sp.diff(fpp, v)
    zero(fp - (1 - v / 2) / sp.sqrt(1 - v / 3))
    zero(fpp - (v / 12 - sp.Rational(1, 3)) / (1 - v / 3) ** sp.Rational(3, 2))
    zero(fppp - (v / 72 - sp.Rational(1, 12)) / (1 - v / 3) ** sp.Rational(5, 2))
    # Differentiate inverse with d/dF=(1/F') d/dv.
    second = sp.diff(1 / fp, v) / fp
    zero(sp.diff(second, v) / fp - (3 * fpp**2 - fp * fppp) / fp**5)
    zero(sp.diff(f**2, v) * w + 2 * w * ((v - 1) ** 2 - 1) / 2)
    assert F(3, 2) ** 2 < 4 * F(4, 3)
    assert F(1, 6) ** 2 > F(1, 12) ** 2 * F(4, 3) ** 3
    assert 3 * F(1, 12) ** 2 / 2**5 > F(1, 10**4)
    assert 2 * F(3, 4) > 1
    print("PASS period energy, inverse derivatives and strict quantitative turn")


def margins():
    # Work with exponents in units of A=10^18. e^-100000A is the
    # tolerance epsilon. Use log(10) < 3.
    A = 10**18
    assert 10**30 // 4 - 300 * A > 5 * 100000 * A
    assert 4 * 10**15 < A // 100
    assert 10**30 - 300 * A - 40 * 3 > 4 * 100000 * A
    assert 35 + 1000 + 100 + 50 + 1 < 100000
    assert 100 - 24 > 35
    assert 1900 - 100 > 1000
    assert 200 - 30 > 1
    assert 2 * 200 * A + 3 * 4 + 3 < 410 * A
    assert 500 - 50 > 417
    assert 100 + 420 + 1 < 530 < 100000
    assert F(2, 5) * 10 < 5 and F(2, 5) * 12 < 5
    # Corrected length and logarithmic derivative comparison.
    assert 3 * F(1, 2) > F("1.01")
    assert 1 + 1 + F(1, 2) > F(7, 3)
    assert 2 * F(10, 3) / F(4, 3) == 5
    print("PASS exponential tolerances and corrected radial margins")


if __name__ == "__main__":
    deficit()
    equations()
    period()
    margins()
