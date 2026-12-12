"""Rational checks of the cap and pair exclusions in PROOF.md."""
from fractions import Fraction as F

# lower bound on v*Gv, H on v, H on v perp, pair threshold
TABLE = [
    (F(1, 3), F(27, 200), F(15, 14), F(24, 25)),
    (F(8, 25), F(11, 100), F(211, 200), F(39, 40)),
    (F(3, 10), F(7, 100), F(26, 25), F(989, 1000)),
    (F(7, 25), F(3, 100), F(51, 50), F(499, 500)),
    (F(27, 100), F(1, 100), F(201, 200), F(4999, 5000)),
]


def check(g, a, b, threshold):
    assert 0 < g < 1 and 0 < a < 1 < b < 2
    k = a * (b - 1) / (b - a)
    assert 0 < k < 1
    assert k / a + (1 - k) / b == 1
    assert ((1 - k) / (1 + k)) ** 2 < threshold <= 1
    # Divide the trace inequality by (1-g)^2, then set z=g/(1-g).
    z = g / (1 - g)
    c2 = (2 - a) ** 2 - a**2
    c1 = -2 * a * b
    c0 = (2 - b) ** 2 / 2 - b**2
    assert c2 > 0 and c0 < 0
    assert c2 * z**2 + c1 * z + c0 > 0
    assert 2 * c2 * z + c1 > 0
    cap = 2 / (2 + k)
    assert 2 * (1 - cap) / cap == k
    return k, cap


def main():
    if not __debug__:
        raise SystemExit("Enable assertions to verify the inequalities")
    for args in TABLE:
        k, cap = check(*args)
        print(f"g >= {args[0]}, pair >= {args[3]}, D bound {k}, cap >= {cap}")
    assert check(*TABLE[0])[1] == F(1748, 1757)
    assert F(199, 200) >= F(1748, 1757)
    # Degenerate case H=I-vv*: 4g^2+(1-g)^2/2 <= (1-g)^2.
    assert 8 * F(131, 500) ** 2 > (1 - F(131, 500)) ** 2
    print("PASS: 5 pair and cap thresholds, repeated direction endpoint")


if __name__ == "__main__":
    main()
