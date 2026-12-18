"""Exact scalar comparisons preventing recovery to a large warp."""

from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")


def ceiling(x):
    d = 2**42
    return Q(-(-x * d // 1), d)


def check():
    table = (
        Path(__file__)
        .with_suffix(".hpp")
        .read_text()
        .split("int valley[] = {")[1]
        .split("}")[0]
    )
    data = list(map(int, table.split(",")))
    assert len(data) == 21
    n = 0
    for i, g0 in enumerate(data, -8):
        b = -Q(i, 8)
        a = Q(0)
        g = Q(g0, 1024)
        h = Q(1, 128)
        assert 0 < g < Q(1, 4)
        while b < Q(9, 8):
            w = g + h
            x, y = sorted((b**2, (b + h) ** 2))
            assert b * (b + h) >= 0
            bot = 2 - 6 * w + x / 2
            assert bot > 0
            extra = -b * a + max(Q(0), -b) / 16 - 3 * a * a / 4 + y / 4
            z = max(Q(0), *((2 - 4 * c + extra) / (2 - 6 * c + x / 2) for c in (0, w)))
            assert 0 <= h * z < Q(1, 16)
            a = ceiling(a + h * z)
            assert h * a < bot
            g = ceiling(g / (1 - h * a / bot))
            assert 0 < g < w and g < Q(1, 4)
            b += h
            n += 1
        assert b == Q(9, 8) and 9 * g < 1 + b * b
    assert 4 * Q(9, 8) ** 2 > 5
    assert 2 - 6 * Q(1, 4) > 0
    print(f"PASS {len(data)} valley barriers, {n} exact steps")


if __name__ == "__main__":
    check()
