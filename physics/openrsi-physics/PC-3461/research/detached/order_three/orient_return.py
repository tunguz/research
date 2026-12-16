"""Exact section and variation checks for orient_return.hpp."""

from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")


def barriers(b, L, H):
    m = Q(1, 24) + 1 / (3 * b**2)
    assert b >= 2 and 0 < L < Q(10, 3) < H
    assert 3 * L - 10 + 2 * L / b**2 < 0
    assert 3 * H - 10 - H * ((6 + H) / 24 + H / (3 * b**2)) > 0
    assert m * H < 1
    return m


def checks():
    # At b>=2 and G<=1/3+b^2/24 the angular cap applies with z=0.
    assert Q(5, 8) * 2**2 > 2
    barriers(Q(2), Q(11, 4), Q(19, 4))
    raw = Path(__file__).with_suffix(".hpp").read_text()
    table = raw.split("double sections[][8] = {")[1].split("};")[0]
    rows = [
        tuple(Q(float(c)) for c in line.strip(" {},").split(","))
        for line in table.splitlines()
        if line.strip()
    ]
    assert len(rows) == 6
    margins = []
    for b, a, d, L, H, cg, ca, cu in rows:
        assert all(Q(float(v)) == v for v in ((L + H) / 2, (H - L) / 2))
        assert all(int(v) == v > 0 for v in (cg, ca, cu))
        assert 0 < 2 * d <= a * b and 48 * a < b**3
        m = barriers(b, L, H)
        T = max(Q(5, 2) * H - 10, 10 - Q(5, 2) * L + m * L**2)
        rg = 24 * a / b**3 + cg / (ca * b)
        ra = -Q(1, 2) + 24 * ca * (a / 2 + d / b) / (cg * b**2) + ca / (cu * b)
        ru = -1 + m * H + cu * d * (H + 24) / (cg * b**2) + cu * d / 4
        rj = Q(5, 2) - 2 * m * H - (H**2 + 24 * T) / (cg * b**3)
        margins.append(rj - max(rg, ra, ru, 0))
    assert min(margins) > 0
    print(
        f"PASS six angular return sections, minimum strict gap {float(min(margins)):.7g}"
    )


if __name__ == "__main__":
    checks()
