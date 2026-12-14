"""Check grid coverage, parameter reductions and saved counts for NINTH_FLOW.md."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path

import sympy as sp

import eighth_flow
import ninth_flow as flow
from verify_compact_flow import exp_bounds
from verify_deep_flow import affine
from verify_eighth_flow import tangent
from verify_volume_cut import volume


def k(m):
    return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)


def z(n):
    return 3 * Q(n, 1024) - 1


def bounds():
    m, g, P, D, X, t = sp.symbols("m g P D X t", positive=True)
    A = 2 * m**3 * (1 - m)
    assert sp.cancel((2 * g * P * D) ** 2 / (g * g * P / A) - 4 * A * P * D**2) == 0
    g0 = m * X * sp.sqrt(t)
    P0 = 2 * m * (1 - m) / X**2
    assert sp.cancel(g0**2 * P0 - A * t) == 0
    assert (
        sp.cancel(k(m) / (2 * g0 * P0) - 2 * m * (1 - m) * (1 - 2 * m) * X / sp.sqrt(t))
        == 0
    )
    assert (
        sp.expand(sp.diff(k(m), m) - 8 * m**2 * (1 - m) * (3 - 13 * m + 12 * m**2)) == 0
    )
    assert sp.expand(3 - 13 * m + 12 * m**2 - (3 * m - 1) * (4 * m - 3)) == 0
    assert Q(424, 1024) == Q(53, 128) and Q(432, 1024) == Q(27, 64)
    assert Q(448, 1024) == Q(7, 16)
    assert Q(16, 99) > Q(6, 16) ** 2 and Q(4, 9) / Q(3, 4) > Q(12, 16) ** 2
    assert 2 < Q(23, 16) ** 2
    assert exp_bounds(9 * z(439))[1] < 16 < exp_bounds(9 * z(447))[0]
    assert Q(float(".04166")) < Q(1, 24)
    # The ten residual closed boxes are inside the two unions used for cuts.
    old = eighth_flow.REMAINDER
    assert len(old) == 10
    for a, i, j in old:
        assert (2 <= a <= 3 and 7 <= i <= 12 and j == 2) or (
            4 <= a <= 5 and 6 <= i <= 7 and j == 1
        )
    assert (
        min(Q(a, 8) * Q(i, 64) ** 2 for a, i, _ in old)
        > 2 * Q(473, 1024) ** 3 * (1 - Q(473, 1024)) / 24
    )
    # Lower and middle grids.
    u = Q(7, 16)
    assert 2 * k(u) ** 2 > Q(1, 1024)
    assert 2 * u * (1 - u) * (1 - 2 * u) == Q(63, 1024) > Q(4, 66)
    assert 66**23 < 8**47
    assert 32**23 < Q(86, 16) ** 48
    assert k(Q(462, 1024)) > Q(1, 2**44)
    # P>=2/9 implies X<=3/2. For c>=-5/16, g<=m t^(1/48).
    assert Q(1, 2) / Q(2, 9) == Q(3, 2) ** 2 and Q(1, 2) - Q(23, 48) == Q(1, 48)
    assert exp_bounds(10 * z(449))[0] > 23
    assert exp_bounds(10 * z(462))[0] > 34
    print("PASS angular, volume, jet and ten-box bounds")
    top = k(Q(1, 3))
    for n in (424, 449, 462):
        v = k(Q(n, 1024))
        print(
            "Strip endpoint",
            n,
            "/1024",
            v,
            float(v),
            "percent",
            float(100 * (1 - v / top)),
        )


def grids():
    keys = list(flow.tiles())
    assert len(keys) == len(set(keys))

    def part(i):
        return {key[1:] for key in keys if key[0] == i}

    def grid(n0, n1, j0, j1):
        return set(product([1], range(j0, j1 + 1), range(n0, n1 + 1)))

    assert part(0) == grid(439, 472, 102, 108)
    assert part(1) == grid(424, 439, 103, 108)
    assert part(2) == grid(440, 446, 103, 108)
    assert part(3) == {(1, 0)}
    assert part(4) == grid(432, 446, 106, 110)
    assert part(5) == grid(432, 446, 101, 104)
    assert part(6) == {(1, j) for j in range(8)}
    assert part(7) == grid(449, 461, 101, 105)
    assert part(8) == {(1, j) for j in range(1, 22)}
    assert part(9) == {(1, j) for j in range(16)}
    assert Q(16, 128) == Q(1, 8) and Q(22, 8) == Q(11, 4)
    assert flow.X_BINS == {
        0: (12, 23),
        1: (6, 23),
        2: (6, 23),
        4: (6, 128),
        5: (6, 86),
        7: (6, 24),
    }
    # S panels have a common displacement for a given n.
    for i, den, low, high in (
        (0, 64, Q(1, 24), Q(1, 8)),
        (1, 64, Q(1, 16), Q(1, 8)),
        (2, 64, Q(1, 16), Q(1, 8)),
        (5, 64, Q(1, 32), Q(1, 16)),
        (7, 128, Q(1, 64), Q(1, 23)),
    ):
        rows = part(i)
        w = (Q(15, 4) if i != 7 else Q(3)) / 2048
        for n in {n for _, _, n in rows}:
            indices = sorted(j - 100 for _, j, r in rows if r == n)
            assert indices == list(range(indices[0], indices[-1] + 1))
            a, b = Q(indices[0], den), Q(indices[-1] + 1, den)
            assert 0 < a - w and a + w <= low and high <= b - w and b + w < 1
    # For deep, even the rounded C++ intermediary is far from a half-integer.
    m = sp.Symbol("m")
    td = (1 - 2 * m) ** 2 * (1 - m) / (2 * m**3)
    assert sp.cancel(td.diff(m) + (1 - 2 * m) * (3 - 4 * m) / (2 * m**4)) == 0
    for n, j in enumerate(
        (131, 127, 124, 120, 117, 113, 110, 107, 104, 101, 98, 95, 92), 449
    ):
        u = Q(2 * n + 1, 2048)
        v = 64 * (1 - 2 * u) * (3 - 4 * u) / (2 * u**4)
        assert abs(v - j) < Q(49, 100) and j < 3 * 64
    print("PASS complete closed grids", len(keys), "tiles")


def logs():
    path = Path(__file__).with_name("ninth_flow_tiles.txt")
    rows = path.read_text().splitlines()
    flow.audit(rows)
    assert [tuple(map(int, row.split()[:-7])) for row in rows] == list(flow.tiles())
    for bad in (
        rows[:-1],
        rows + [rows[1]],
        [rows[0] + " 0", *rows[1:]],
        [" ".join(rows[0].split()[:-1] + ["99"]), *rows[1:]],
    ):
        try:
            with redirect_stdout(StringIO()):
                flow.audit(bad)
        except ValueError:
            continue
        raise AssertionError("Malformed grid was accepted")
    print("PASS missing, duplicate, malformed, excessive-depth records rejected")
    print(path.name, sha256(path.read_bytes()).hexdigest())
    for i, label in enumerate(flow.LABELS):
        print(label, sha256(flow.source(i).encode()).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    affine()
    volume()
    tangent()
    bounds()
    grids()
    logs()
