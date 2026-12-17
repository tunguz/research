"""Exact scalar margins in contact_small.md, not a verification of the ODE."""

from fractions import Fraction as Q
from math import factorial


def axis():
    eps = Q("1e-50")
    assert 10 * eps < 1
    assert 6 * eps**6 < 1
    # Exponential in the energy bound, using exp(1) < 3.
    assert 20 * 3**7 * 3**5 * eps < 1
    assert 500 * eps < 1
    assert 10**4 + 3 * 10**4 * 10**3 * (2 * 10**4 + 1) < 1 / eps
    assert Q("1e-8") < Q(1, 256 * 10**4)
    # sqrt(p_i) <= 2 q_i A_i and q_i A_i <= 4 sqrt(p_i).
    assert Q("1.17") * Q("1.7") ** 2 / 3 < 4
    assert Q("1.4") ** 2 * 6 < 16
    assert 8 * eps > (2 * 10**6 * 10**8 * eps**96) ** 2
    assert 16 * 21 * eps < (eps**103 * eps**-104) ** 2
    # eps^2(1+106 log(1/eps)) is increasing up to this eps.
    exp_lower = sum(Q(1, factorial(i)) for i in range(12))
    assert exp_lower**116 > 1 / eps
    assert 10**7 * (1 + 106 * 116) * eps**2 < Q(".49e-70")
    print("PASS finite comparison and delay margins")


def coefficients():
    # Remaining coefficients of |l_dot| and |u_dot| after substitution.
    W = Q("1e-21")
    assert 2 * 256 < 23**2
    assert 2 * 23 + Q("1.3") * 18 * 512 < 2 * 10**4
    assert Q(".99") * 2 * 10**4 > 10**4 + 10**5 * W
    assert 3 * 10**5 > 10 * 2 * 10**4 + 2 * 10**4
    assert 10**3 + 3 * W * 2 * 10**4 < 2 * 10**3
    assert 10**3 + 2 * 10**4 + W * 10**5 < 4 * 10**4
    # Replacing sqrt(q) and q by exponential bounds for the moments.
    c = Q(".9998")
    a = Q("1e-5")
    assert 2 / c < Q("1.42") ** 2
    assert 2 * Q("1.42") * (2 + 4 * a) < 7
    assert (2 + 2 * a) / c**2 < Q("2.01")
    assert (Q(".5") + a / 4) / Q(".499") ** 2 < 4
    assert 4 * 2 * 10**4 * 10**5 * Q("1e-70") <= Q("1e-58")
    print("PASS coefficient and moment margins")


def response():
    # Bound the negative-time source in units (p_i/q_i)*B_*.
    assert 1 + 10**8 * (1 + 10 * 6 * Q("2.01")) < 10**11
    assert 2 * 4 * (1 + 10**8 * 3 * (4 + 2 * 3)) < 10**11
    assert (6 + 6 * (7 + 2)) * 10**11 < 10**14
    assert 10**8 * Q("1e-20") < Q("1e-11")
    assert 2 * (2 * Q("1e-19") + Q("1e-11")) < Q("1e-9")
    # Absorb the error e and the N part of B_* = 2|y_*| + e + N.
    e = Q("1e-9")
    free = Q("1.08") * (20 * Q("2e-12") + Q(".54") / 2)
    coef = Q("1.08") * (20 * e + Q(".54e-8") + e)
    B = (2 + free) / (1 - e - coef)
    assert B < Q("2.31")
    assert free + coef * B < Q(".30")
    assert Q("2e-12") + e * B < Q("1e-8")
    print("PASS weighted first variation")


def positive_integral():
    # Units M^2. The tails of sech(t)^2, resp. sech(t)^2(1+tanh(t)),
    # up to i are bounded by sech(i)^2, since i < 0.
    c = Q("1.0002")
    assert (2 - c**2 * Q("1e-12")) / c**2 > Q("1.999")
    assert 2 * Q(".99") * Q(".93") ** 2 * (Q("1.999") - Q("2.01e-8")) > Q("3.36")
    assert 2 * Q("1.15") * Q(".3") * Q("2.01") < Q("1.39")
    assert (3 * (1 + Q("1e-8")) + Q("1e-10")) / 8 < Q(".38")
    assert Q(".38") * Q("1.07") ** 2 * Q("1.001") < Q(".45")
    assert (-Q("3.36") + Q("1.39") + Q(".45") + Q(".01")) / 2 < -Q(".7")
    assert Q("2.01") * (
        Q("1.4") ** 2 * Q("1e-6")
        + Q(".0002") * (2 * Q("1.4") * 4 * Q("2.31") + Q("1.4") ** 2 * Q("2.31"))
    ) < Q(".03")
    assert Q("1.17") * (20 * Q("1e-8") + 4 * Q("1e-70")) < Q("1e-5")
    print("PASS final integral contradiction")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    axis()
    coefficients()
    response()
    positive_integral()
