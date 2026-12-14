"""Mode identities and scalar margins for CUT_TRANSVERSALITY.md."""

from fractions import Fraction as F

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def mode():
    A, B, G, L, r, v, p = sp.symbols("A B G L r v p")
    C = 2 * G + L - 2 + v**2 - r * v
    shell = (2 * G - 4) * v + L * p + v**3 - r * v**2
    assert sp.expand(shell - v * C - (L * p - (2 + L) * v)) == 0
    energy = (
        20 * A * (r * A + G * B) + G * v * B**2 + 2 * G * B * (-10 * A - 3 * r * B / 2)
    )
    assert sp.expand(energy - 20 * r * A**2 - (v - 3 * r) * G * B**2) == 0
    print("PASS shell cancellation and mode energy")


def entrance():
    # e^-x >= 1-x, x=10^-5.
    L = F(1, 10**8)
    lower = 6 * (1 - F(1, 10**5)) - 4
    assert lower > F("3.15") * F(".6")
    assert lower + F(".6") ** 2 - F(".15") * F(".6") > F("2.26")
    assert (14 + F(".008")) / 2 < 8
    assert (F("2.26") - F(".024")) / (2 + L) > F("1.1")
    assert 1 + 64 * L + F(".001") < F("1.01")
    assert 14 * 402 + 100 < 5800
    trim = 122 * 10**11 + 1
    assert 5900 + 15 * (402 + trim) < 10**15
    assert 4 * (810 + trim) + 12 < 10**14
    assert F(".001") * (1 - F(".001")) * (1 - F(".012")) > F(".0001")
    assert 10**14 + 12 + 90 * 2 + 15 * (810 + trim) < 10**15
    print("PASS entrance at G near one and both short-axis margins")


def cut():
    assert F("4.5") * 3 + 9 <= 23
    # (9/4)e^(23/4) < 800 from e < 2.72 and exp(.25) >= 1.25.
    assert F(9, 4) * F("2.72") ** 6 / F("1.25") < 800
    assert (23 * 16 + 3 * 16**2 + 2 * 9 * F(".01")) * F(8, 3) < 60**2
    assert 23 + F("1.5") * (60 + 16) < 140
    assert 3 * 140 + 60 == 480
    assert 17 + 480 * 2 + 32 * 2 * 10**13 < 10**15
    assert 480 // 10 + 32 * 2000 < 65000
    assert 10**15 + 10**15 // 2 + 10 < 10**16
    assert 60001 + 65000 // 2 < 100000
    # Coefficients of 1 and log M checked separately.
    assert 2 * 10**13 + 2 < 10**18 // 6 and 2000 < 10**7 // 6
    assert 10**16 + 2 < 10**18 // 12 and 100010 < 10**7 // 12
    print("PASS corrected radial loss, mode norm and residual tolerance")


if __name__ == "__main__":
    mode()
    entrance()
    cut()
