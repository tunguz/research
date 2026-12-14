"""Exact checks for SMALL_DIRECTION.md and the tilt in MIDDLE_FLOW.md."""

from math import factorial

from sympy import Rational as Q, diff, simplify, symbols


def check_zero(value):
    assert simplify(value) == 0


def k(s):
    return 8 * s**3 * (1 - s) ** 2 * (1 - 2 * s)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    g, v, lam, x = symbols("g v lam x")
    P = v + 2 * g * (1 - g)
    D = lam + 2 * (1 - g) * (P - g)
    F = 2 * g * P * D
    check_zero(6 * g + P / g + 2 * D / P - 4 - v * (1 / g + 2 / P) - 2 * lam / P)
    check_zero(F.subs({v: 0, lam: 0}) - k(g))
    check_zero(diff(F, v) - 4 * g * (1 - g) * (2 * P - g) - 2 * g * lam)
    check_zero(diff(k(g), g) + 8 * g**2 * (1 - g) * (3 - 4 * g) * (3 * g - 1))
    A = 3 * g - 1
    H = 1 + A * x + v * x**2
    check_zero(v - A**2 / 4 - v * H + (diff(x * H, x) - H) ** 2 / (4 * x**2))
    check_zero(F.subs({v: A**2 / 4, lam: 0}) - k((1 - g) / 2))

    assert Q(".022") < k(Q(".45")) < k(Q(".42")) < Q(".032")
    assert Q(".022") / 512 > Q(1, 25000)
    assert 8 * Q(".37") ** 2 * Q(".499") * Q(".996") * Q(".11") > Q(".05")
    assert 8 * Q(1, 9) * Q(1, 2) * Q(".13") > Q(".05")
    assert min(k(Q(".296")), k(Q(".37"))) > Q(".041")

    # Energy and comparison errors up to the possible first cut.
    assert 3**6 * 25000 * (3 * 10**18) ** 5 < 10**100
    q = Q("1e-30")
    assert 6 * q * 1000**3 / 6 <= Q("1e-21")
    assert 6 * q * 1000**4 / 24 <= Q("1e-18")
    h = Q("2e-12")
    assert (1 + Q("4e-6") + 2 * h) / Q(".9") ** 2 < Q("1.3")
    assert Q("1.3") * h + (Q("4e-6") + h) ** 2 / (4 * Q(".9") ** 2) < Q("1e-11")
    assert sum(Q(17, 2) ** j / factorial(j) for j in range(21)) > 80 / Q(".022")
    assert 17 * 100 * Q("1e-84") < Q("1e-80")
    print("PASS axis identity, double-end cancellation, energy and cut margins")

    # Derivatives of the affine log volume and the curvature bound.
    b, H = symbols("b H")
    d1 = 3 - b * H / 2
    d2 = H**2 * b * (2 - b) * (1 - b) / 4 + b * (3 - H) * (4 - H) / 2
    check_zero(
        diff(d1, b) * (-H * b * (2 - b) * (1 - b) / 2)
        - diff(d1, H) * (3 - H) * (4 - H)
        - d2
    )
    w = d1**3 / 8 - d2
    check_zero(diff(w, H, 2) - (3 * d1 * b**2 / 16 - b * (2 - b) * (1 - b) / 2 - b))
    check_zero(d2.subs(H, 2) - 1 + (1 - b) ** 3)
    check_zero((d2 / d1**3).subs(H, 3) - 2 * b * (1 - b) / (3 * (2 - b) ** 2))
    check_zero((2 - b) ** 2 - 8 * b * (1 - b) - (3 * b - 2) ** 2)
    m = Q(447, 1024)
    assert (m / Q(".17")) ** 3 > 16
    assert 16 * 4 * (1 - m) * (2 - 4 * m) < 10
    assert k(Q(449, 1024)) > Q(1, 40) and 2 * Q(1, 40) > Q(7, 12) ** 6
    assert m**2 * Q(1, 2) * Q(7, 2) ** 2 > 1
    assert m**2 * Q(3, 8) * 4**2 > 1
    print("PASS affine curvature, exterior power conditions and grid margins")


if __name__ == "__main__":
    main()
