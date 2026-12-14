"""Exact checks and saved-grid audit for EIGHTH_FLOW.md, without integration."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path

import sympy as sp

import eighth_flow as flow
from verify_compact_flow import exp_bounds
from verify_deep_flow import affine
from verify_volume_cut import volume


def tangent():
    R, p, L, H, J, G = sp.symbols("R p L H J G")
    dr, dp, dl, dh, du = sp.symbols("dr dp dl dh du")
    Z = (p**2 + p * H + H**2) / 3
    dz = Z.diff(p) * dp + Z.diff(H) * dh
    dg = G * (du - dl / L) / 3
    dj = -J * (du + dl / L)
    gap = 6 * G - (4 - L - J + 4 * R * p - 2 * Z)
    var = sum(
        gap.diff(x) * dx for x, dx in zip((R, p, L, H, J, G), (dr, dp, dl, dh, dj, dg))
    )
    rhs = 4 * (p * dr + R * dp) - 2 * dz + (2 * G + J - L) * dl / L
    assert sp.cancel(var - (2 * G - J) * du + rhs) == 0

    x, y, m, a, b, x0, m0, s = sp.symbols("x y m a b x0 m0 sigma")
    for X, t, dx, dy in [
        (x + a * (y - x0) + b * (m - m0), y + b * (m - m0), s - a, 1),
        (x, y + a * (x - x0) + b * (m - m0), s, 1 - a * s),
    ]:

        def delta(f):
            return dx * f.diff(x) + dy * f.diff(y)

        assert sp.expand(delta(X) - s) == sp.expand(delta(t) - 1) == 0
        g = m * X * sp.sqrt(t)
        P = 2 * m * (1 - m) / X**2
        assert sp.cancel(delta(sp.log(g**2 * P)) - 1 / t) == 0
        assert sp.cancel(-delta(sp.log(P)) / 2 - s / X) == 0
    # Constant rounding error e includes the recentering of physical time.
    e, tau, ref, yc = sp.symbols("e tau ref yc")
    center = yc + tau * (m0 - ref) + e
    yy = center + (y - yc) - e - a * (x - x0) + (tau - b) * (m - m0)
    assert sp.expand(yy + a * (x - x0) + b * (m - m0) - (y + tau * (m - ref))) == 0
    print("PASS differentiated constraint, tangent weights and recentering")


def bounds():
    def k(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    def A(m):
        return 2 * m**3 * (1 - m)

    # The two signed comparisons are available even for very small K.
    assert Q(1, 100) > Q(81, 2**32) > Q(1, 2**48)
    assert exp_bounds(Q(4))[1] < 64
    assert exp_bounds(Q(9, 2))[1] < 100
    assert exp_bounds(Q(35, 16))[0] > 8
    assert Q(4, 9) / 4 > Q(".11")
    assert Q(1, 8) < Q(24, 64) ** 2
    assert Q(4, 27) * 2 * 8 < 3
    assert A(Q(1, 3)) / 64 > Q(".00077")
    assert A(Q(1, 2)) / 8 == Q(".015625")
    m = Q(7, 16)
    assert 7 * (3 * m - 1) == Q(35, 16)
    assert k(m) == Q(float(".026495933532714844"))
    assert Q(1, 2) / Q(3, 2) ** 2 < Q(2, 8)
    assert m * Q(3, 2) / 10 > Q(4, 64)
    assert Q(1, 2) * (1 - 2 * m) * 2 * 10 < 3
    assert A(m) / 100 > Q(".0006")
    assert k(Q(1, 3)) < Q(".043896")
    assert Q(86, 256) < Q(23, 64)
    # M, S and X bins used for all tilted calculations.
    assert Q(368, 1024) == Q(23, 64)
    assert Q(flow.START, 1024) == Q(94, 256)
    assert exp_bounds(7 * (3 * Q(444, 1024) - 1))[0] > 8
    assert exp_bounds(7 * (3 * Q(368, 1024) - 1))[0] > Q(8, 5)
    shift = Q(13, 2048)
    assert 0 < Q(3, 32) - shift and Q(3, 32) + shift < Q(1, 8)
    assert Q(5, 8) + shift < Q(21, 32) and Q(21, 32) + shift < 1
    assert Q(16, 99) > Q(6, 16) ** 2
    assert 8**5 < Q(39, 16) ** 12
    assert exp_bounds(8 * (3 * Q(9, 20) - 1))[0] > 16
    assert A(Q(473, 1024)) < 24 * Q(147, 32768)
    assert flow.STOP == 431 and exp_bounds(8 * (3 * Q(431, 1024) - 1))[0] > 8
    assert Q(416, 1024) == Q(13, 32)
    assert Q(1, 2) * (1 - 2 * Q(13, 32)) * 2 * 10 < 2
    assert A(Q(13, 32)) / 100 > Q(".0006")
    assert k(Q(13, 32)) == Q(float(".035455092787742615"))
    assert exp_bounds(9 * (3 * Q(7, 16) - 1))[0] > 16
    print("PASS rational grid margins")
    top = k(Q(1, 3))
    old = k((1 + Q(169, 1024) ** 2) / 3)
    new = k(Q(424, 1024))
    print(
        "Strip endpoint",
        new,
        float(new),
        "percent",
        float(100 * (top - new) / top),
        "width factor",
        float((top - new) / (top - old)),
    )


def late_grid(start=416):
    # Independent interval formulation of the three cuts in section 2.
    def product_range(*args):
        lo = r = Q(1)
        for a, b in args:
            lo *= a
            r *= b
        return (lo, r)

    def scale(v, a):
        return product_range(v, (a, a))

    def overlap(x, y):
        return max(x[0], y[0]) <= min(x[1], y[1])

    def k(x):
        return 8 * x**3 * (1 - x) ** 2 * (1 - 2 * x)

    def A(x):
        return 2 * x**3 * (1 - x)

    out = set()
    for n in range(start, 512):
        a, b = Q(n, 1024), Q(n + 1, 1024)
        B = (
            A(a) / exp_bounds(9 * (3 * b - 1))[1],
            A(b) * min(Q(1, 8), 1 / exp_bounds(8 * (3 * a - 1))[0]),
        )
        if B[0] > B[1]:
            continue
        K = (k(b), k(a))
        K2 = product_range(K, K)
        xmax = Q(3, 2) if a >= Q(7, 16) else Q(2)
        for j in range(22):
            P = (max(Q(j, 8), 2 * a * (1 - a) / xmax**2), Q(j + 1, 8))
            if P[0] > P[1]:
                continue
            for i in range(24):
                g = (Q(i, 64), Q(i + 1, 64))
                if not overlap(B, product_range(g, g, P)):
                    continue
                for idx in range(16):
                    D = (Q(idx, 8), Q(idx + 1, 8))
                    if overlap(K, scale(product_range(g, P, D), 2)) and overlap(
                        K2, scale(product_range(P, B, D, D), 4)
                    ):
                        out.add((j, i, idx))
    return out


def grids():
    jobs = list(flow.tiles())
    assert len(jobs) == len(set(jobs))

    def part(i):
        return {k[1:] for k in jobs if k[0] == i}

    assert part(0) == set(product(range(22), range(24), range(24)))
    assert part(1) == set(product(range(2), range(4, 24), range(24)))
    assert len(part(2)) + len(part(3)) + len(part(4)) == (444 - 376) * 18
    assert part(2) | part(3) | part(4) == set(
        product([1], range(103, 121), range(376, 444))
    )
    assert part(4) == {(1, j, n) for n, j in flow.VOLUME}
    assert part(5) | part(7) | part(8) == set(
        product([1], range(103, 121), range(368, 431))
    )
    assert sum(len(part(i)) for i in (5, 7, 8)) == 63 * 18
    assert part(7) == set(product([1], range(103, 121), range(401, 419))) - {
        (1, 107, 401)
    }
    assert part(8) == set(product([1], range(103, 121), range(419, 422))) - {
        (1, 104, 421)
    }
    wanted = late_grid()
    assert len(wanted) == 227
    assert not late_grid(start=473).intersection(flow.REMAINDER)
    assert all(n * i * i >= 147 for n, i, j in flow.REMAINDER)
    assert part(6).isdisjoint(flow.REMAINDER) and part(6) | flow.REMAINDER == wanted
    assert len(flow.REMAINDER) == 10
    assert all(
        (a in (2, 3) and j == 2 and 7 <= i <= 12)
        or (a in (4, 5) and j == 1 and 6 <= i <= 7)
        for a, i, j in flow.REMAINDER
    )
    print("PASS closed grids", len(jobs), "tiles")


def logs():
    path = Path(__file__).with_name("eighth_flow_tiles.txt")
    rows = path.read_text().splitlines()
    flow.audit(rows)
    for bad in (
        rows[:-1],
        rows + [rows[0]],
        ["0", *rows[1:]],
        [rows[0] + " 0", *rows[1:]],
    ):
        try:
            with redirect_stdout(StringIO()):
                flow.audit(bad)
        except ValueError:
            continue
        raise AssertionError("Malformed log accepted")
    print("PASS missing, duplicate and malformed record tests")
    print(path.name, sha256(path.read_bytes()).hexdigest())
    limits = path.with_name("eighth_flow_limits.txt")
    pending = set(flow.REMAINDER)
    for row in limits.read_text().splitlines():
        fields = row.split()
        k = tuple(map(int, fields[:3]))
        assert fields[3:5] == ["1", "FAIL"] and k in pending
        pending.remove(k)
        assert fields[-3].startswith("depth") and fields[-2].startswith("nodes")
        depth = int(fields[-3][5:])
        assert (depth == 55) == (k == (2, 11, 2)) and 0 <= depth <= 55
        assert fields[-1].startswith("work") and int(fields[-1][4:]) > 0
    assert not pending
    print("PASS inconclusive records match the exact complement")
    print(limits.name, sha256(limits.read_bytes()).hexdigest())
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
