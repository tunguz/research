"""Exact inequalities for CC_MIDDLE_BOUNDS.md. Run with assertions enabled."""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions are required")


def maximum_principle():
    from sympy import Rational, diff, simplify, symbols

    L = symbols("L", positive=True)
    R, p, H = symbols("R p H", real=True)
    G6 = 4 - L + 4 * R * p - 2 * (p**2 + p * H + H**2) / 3
    D = 2 * R - H / 3
    root = L ** Rational(1, 3)
    F0 = root * (4 - L - 2 * H**2 / 3)
    assert simplify(F0 - root * (G6 + 2 * p**2 / 3 - 2 * p * D)) == 0
    dt = diff(F0, H) * (1 - L - R * H) + diff(F0, L) * L * H
    assert simplify(dt - 2 * root * H**2 * D / 3) == 0


def energy_blocks():
    # We enlarge both decimal thresholds in the program.
    a = F(151, 1000)
    v = F(59, 10000)
    assert F.from_float(0.15) < a
    assert F.from_float(0.00585) < v
    e = F(1, 16)
    assert a**2 + a**2 / (1 - a) < e
    d = F(1, 16)
    assert d**2 + d**2 / (1 - d) + 8 * v < e
    assert F(1, 4) ** 2 >= e and F(3, 10) ** 2 / F(13, 10) > e
    h, p = F(1, 4), F(1, 2)
    z = (p**2 + p * h + h**2) / 3
    assert F(1, 4) - F(1, 4) ** 2 - F(3, 40) - z / 2 > F(1, 32)
    assert 9 * v < p
    assert F(3, 4) * F(111, 100) ** 3 > 1
    assert F(13, 10) * F(92, 100) ** 3 > 1
    peak = max(-F(1, 4) + 3 * F(11, 100), F(3, 10) - 3 * F(8, 100))
    assert peak + 2 * z < p
    assert 6 - h / 2 > F(9, 2)


def cuts():
    assert F(1, 4) * (1 - F(1, 9)) > F(1, 8)
    # Long pair-5 cut: 1 <= lambda <= 3/2.
    assert F.from_float(0.35) > F(1, 3)
    assert F(4, 27) > F(1, 8)
    # Short pair-5 cut: 1 <= lambda <= 4.
    assert F(1, 3) > F(1, 8) and F(4, 27) > F(1, 8)
    for y in (F(1, 32), F(1, 2)):
        assert (1 + 4 * y) ** 2 < 128 * y * (1 - y)

    assert F(1, 8) / (1 - F(3, 32)) < F(1399, 10000) < F.from_float(0.14)
    # Lower bound log(v) >= 2(v-1)/(v+1), v >= 1.
    assert F(5, 2) ** 2 > 6
    for L, H in ((F(9, 2), 2), (4, F(5, 2))):
        v = F(8) / L
        assert F(H, 4) + F(1, 32) < 2 * (v - 1) / (v + 1)


if __name__ == "__main__":
    maximum_principle()
    energy_blocks()
    cuts()
    print("PASS analytic maximum principle, invariant-region inequalities, pre-cut bounds and step estimates.")
