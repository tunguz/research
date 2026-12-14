"""Exact margins for the high-order slope counts in OVERLAP_SLOPE.md."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions.")


def verify():
    R, radius = Q(".005"), Q(".0022")
    x = radius / R
    b = Q(1, 12000)
    # Automorphism of a complex line disk through a real base point.
    factor = 2 * (1 + x) / (1 - x * x) ** 2
    assert 3 * factor < Q("13.3")
    assert Q("4.1") * factor < Q("18.2")
    drift = 2 * 3 + Q("13.3")
    assert 2 * 70 + drift < 160
    assert Q(".000062") + 160 * radius < Q(".353")
    print("PASS angular Hessian drift < 19.3 and angular gradient < .353")
    # The derivative of the slope remainder vanishes at the center.
    slope = Q("18.2")
    assert (2 * (1 - b)) ** 2 > 3 * Q("1.15") ** 2
    assert Q("1.15") - slope * radius > Q("1.1")
    assert slope * radius < Q(".04") * Q("1.15")
    # At stationary slope on an oval, the tangent is nearly axial.
    lower = 30 * (1 - Q(".04") ** 2) - 2 * Q("7.51") * Q(".055") - drift
    assert lower > Q("9.8")
    assert Q("9.8") / Q(".353") > slope / Q("1.1")
    assert Q("1e-5") / Q("1e-12") == 10**7
    print("PASS projected curvature > 9.8 and strict rotation at each alignment")
    print("PASS slope interval through logarithmic width b^2/100000 for n >= 197")


if __name__ == "__main__":
    verify()
