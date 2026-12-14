"""Exact checks of projection formulas and domain overlaps in UNIFORM_FLOW.md."""

from fractions import Fraction as Q
from pathlib import Path

import sympy as sp
import uniform_flow


def affine():
    g, P, D, t = sp.symbols("g P D t", positive=True)
    K = 2 * g * P * D
    b = g**2 * P

    def F(v):
        return 4 * (1 - v) * b * (b - v**3) - K * v**3

    assert (
        sp.cancel(
            F(g * t) / (2 * g**4 * P) - (2 * (1 - g * t) * (P - g * t**3) - D * t**3)
        )
        == 0
    )
    assert (
        sp.cancel(
            F(g / t) * t**4 / (2 * g**4 * P) - (2 * (t - g) * (P * t**3 - g) - D * t)
        )
        == 0
    )
    # A negative direction of magnitude at least 1 cannot have t <= 1/8.
    u = Q(1, 8)
    assert 2 * (1 - u) * (Q(4, 81) - u * u) > 4 * u / 9
    assert 12**3 < 8**5
    assert 3**2 * 8 < Q(17, 2) ** 2
    assert 3**2 * 3 < Q(21, 4) ** 2
    print("PASS both polynomial cuts and volume thresholds")


def faces():
    r, theta = sp.symbols("r theta", positive=True)
    for g, D, dr, dt in [
        (r, r * theta, r / (6 + 3 * theta), -1),
        (r * theta, r, 1, -theta / (r * (1 - 1 / (3 + 6 * theta)))),
    ]:
        M = 4 * g**2 * (2 * g + D)
        assert sp.cancel(dr * sp.diff(M, r) + dt * sp.diff(M, theta)) == 0
    # At D_0=0 take a=log(2r), b=log(theta), so delta b / delta a=b/a.
    a, b = sp.symbols("a b")
    for c in [b / (-3 * (3 * a + b)), -b / (-3 * (3 * a + 2 * b))]:
        assert sp.cancel(a * sp.diff(c, a) + b * sp.diff(c, b)) == 0
    lower = (4 - 1 / theta) ** 3 / (27 * theta)
    assert (
        sp.cancel(
            sp.diff(lower, theta)
            - 4 * (1 - theta) * (4 * theta - 1) ** 2 / (27 * theta**5)
        )
        == 0
    )
    assert lower.subs(theta, Q(1, 2)) == Q(16, 27) > Q(".38")
    assert (4 - Q(".38")) / 6 > Q(".60")
    assert Q(2, 3**37) / (37 * (1 - Q(1, 9))) < Q(1, 2**50)
    assert Q(11, 40) + Q(1, 4) + Q(1, 32) < Q(61, 100)
    assert (1 + 2 * Q(61, 100)) ** 2 < 5
    print("PASS both pairs of face directions and weighted vertex margins")


def strip():
    def angular(d):
        m = (1 + d * d) / 3
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    top = angular(Q(0))
    previous = angular(Q(81, 1024))
    lower = angular(Q(361, 4096))
    assert Q(18, 64) ** 2 == Q(81, 1024) and Q(19, 64) ** 2 == Q(361, 4096)
    assert Q("1.5422") < (top - lower) / (top - previous) < Q("1.5423")
    assert Q(".022707") < 100 * (top - lower) / top < Q(".022708")
    assert Q(".04388577981877") < lower < Q(".04388577981878")
    print("PASS exact comparison of angular widths")


def cover():
    jobs = set(uniform_flow.tiles())
    z = 3 * Q("686.875") / 2048 - 1
    assert 0 < z < Q(81, 1024) ** 2
    assert Q(1, 2**19 - 1) < z / 1296 and Q(1, 127) < 2 * z
    assert Q(688, 2048) == Q(86, 256)
    assert Q(128, 256) == Q(1, 2)
    for side in (0, 1):
        for n in range(85, 128):
            spans = []
            for i, j, k in jobs:
                if (side, n) != (i, k):
                    continue
                if j >= 100:
                    spans.append((Q(j - 100, 32), Q(j - 99, 32)))
                else:
                    s = Q(2) ** (j - 15)
                    spans.append((1 - 4 * s, 1 - 2 * s))
            spans.sort()
            assert all(left[1] == right[0] for left, right in zip(spans, spans[1:]))
            assert spans[0][0] == (Q(1, 8) if side else Q(11, 32))
            assert spans[-1][1] == 1 - Q(1, 128 if side else 2**19)
    print("PASS exact angular and volume overlaps")
    path = Path(__file__).with_name("uniform_flow_tiles.txt")
    uniform_flow.audit(path.read_text().splitlines(), jobs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    affine()
    faces()
    strip()
    cover()
