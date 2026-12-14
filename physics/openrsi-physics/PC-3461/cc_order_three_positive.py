"""Exact comparisons for the two orientations in CC_ORDER_THREE_POSITIVE.md."""

from fractions import Fraction as F

from sympy import diff, log, simplify, sqrt, symbols

from cc_order_three import identities, phase_box


def comparison():
    # Bounds on L before the starting section and the proper velocity R there.
    assert F(1, 4) * (1 - F(1, 9)) > F(1, 8)
    assert F(17, 20) / 3 > F(1, 8)
    for y in (F(1, 32), F(1, 2)):
        assert (1 + 4 * y) ** 2 < 128 * y * (1 - y)

    # The backward comparison on a quarter step uses exp(1) < 3.
    increment = 3 * F(1, 4) ** 2 / 2
    assert F(1, 8) / (1 - increment) < F(14999, 100000)
    assert F(14999, 100000) < F.from_float(0.15)

    # Integrate B(u)/(u^2-1), u=-R>1, with terminal constant zero.
    u = symbols("u", positive=True)
    B = u - sqrt(u**2 - 1)
    assert simplify(diff(log(1 - B**2), u) - B / (u**2 - 1)) == 0


if __name__ == "__main__":
    identities()
    phase_box()
    comparison()
    print("PASS oscillator, Sturm bounds, central-section estimates and terminal primitive.")
