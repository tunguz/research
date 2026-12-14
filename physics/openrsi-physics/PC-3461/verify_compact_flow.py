"""Exact algebra, chart overlaps and log audits for COMPACT_FLOW.md."""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import sympy as sp

import compact_flow
import compact_jets
import trijet


def exp_bounds(u):
    # Positive Taylor series with a geometric tail bound.
    assert 0 <= u < 32
    n = 32
    low = sum(u**k / factorial(k) for k in range(n))
    return low, low + u**n / factorial(n) / (1 - u / (n + 1))


def affine():
    g, P, D, r = sp.symbols("g P D r", positive=True)
    b = g**2 * P

    def F(v):
        return 4 * (1 - v) * b * (b - v**3) - 2 * g * P * D * v**3

    A = 2 * (r - g) * (P * r**3 - g) - D * r
    B = 2 * (1 - g * r) * (P - g * r**3) - D * r**3
    assert sp.expand(F(g / r) * r**4 - 2 * g**4 * P * A) == 0
    assert sp.expand(F(g * r) - 2 * g**4 * P * B) == 0

    x, t, m, a, beta, t0, m0, sigma = sp.symbols("x t m a beta t0 m0 sigma", real=True)
    X = x + a * (t - t0) + beta * (m - m0)

    def diff(f):
        return (sigma - a) * sp.diff(f, x) + sp.diff(f, t)

    assert sp.expand(diff(X) - sigma) == 0
    u = sp.log((m * X * sp.sqrt(t)) ** 2 * 2 * m * (1 - m) / X**2)
    assert sp.cancel(diff(u) - 1 / t) == 0
    assert sp.cancel(diff(sp.log(X)) - sigma / X) == 0

    # Physical chart variation and the two invariants.
    L, J, s = sp.symbols("L J s", positive=True)

    def jet(f):
        return (
            g * s * sp.diff(f, g)
            + L * (1 - 3 * s) * sp.diff(f, L)
            + J * (3 * s - 2) * sp.diff(f, J)
        )

    assert sp.expand(jet(g**3 * L) - g**3 * L) == 0
    assert sp.expand(jet(g**3 * L**2 * J)) == 0
    assert sp.cancel(jet(-sp.log(g * L) / 2) - s + Q(1, 2)) == 0
    assert (
        sp.expand(
            B.subs({P: g * L, D: J * g * L / 2})
            - (2 * (1 - g * r) * (g * L - g * r**3) - J * g * L * r**3 / 2)
        )
        == 0
    )
    print("PASS both signs, shear and physical variations")


def margins():
    def angular(m):
        return 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)

    def at(d):
        return angular((1 + d * d) / 3)

    top = at(Q(0))
    prev = at(Q(361, 4096))
    current = at(Q(441, 4096))
    assert Q(".04387351059185859") < current < Q(".04387351059185860")
    assert Q("2.23088") < (top - current) / (top - prev) < Q("2.23089")
    assert Q(".050658") < 100 * (top - current) / top < Q(".050659")

    z = 3 * Q("687.96875") / 2048 - 1
    assert Q(1, 127) < 2 * z and 0 < z < Q(361, 4096) ** 2
    assert Q(688, 2048) == Q(86, 256)
    assert Q(4, 9) / Q(11, 4) == Q(16, 99) > Q(3, 8) ** 2
    assert Q(16, 99) ** 3 > Q(1, 16) ** 2
    assert Q(2, 9) > Q(7, 16) ** 2
    assert exp_bounds(Q(2))[1] < 8
    assert exp_bounds(Q(4, 3))[1] < 4
    assert exp_bounds(Q(5, 2))[1] < Q(25, 2)
    assert exp_bounds(Q(5, 3))[1] < Q(86, 16)

    low = Q(120, 256)
    assert low == Q(15, 32) and 3 * low - 1 == Q(13, 32)
    assert angular(low) < Q(1, 64)
    assert exp_bounds(Q(13, 8))[0] * Q(".21") > 1
    assert (low * 2) ** 2 * Q(".08") > Q(1, 4) ** 2
    assert Q(4, 9) / Q(86, 16) ** 2 > Q(1, 128)
    assert exp_bounds(Q(25, 4))[1] / 8 < 68
    print("PASS angular widths, t and X thresholds and physical jet bounds")


def cover():
    jobs = compact_flow.tiles()
    grids = [
        (7, 96, 85, 128),
        (6, 8, 85, 128),
        (6, 64, 85, 128),
        (6, 86, 114, 120),
        (6, 32, 120, 128),
        (6, 86, 85, 114),
    ]
    assert len(set(jobs)) == len(jobs) == 4472
    for side, (start, stop, n0, n1) in enumerate(grids):
        group = [(j, n) for i, j, n in jobs if i == side]
        assert {n for _, n in group} == set(range(n0, n1))
        for n in range(n0, n1):
            spans = []
            for j, k in group:
                if k != n:
                    continue
                if j >= 100:
                    u, v = Q(j - 100, 32), Q(j - 99, 32)
                else:
                    h = Q(2) ** (j - 15)
                    u, v = 1 - 4 * h, 1 - 2 * h
                stopi = 64 if side == 0 and u < Q(1, 4) else stop
                spans.append((u, v, Q(start, 16), Q(stopi, 16)))
            spans.sort()
            assert spans[0][0] == (Q(1, 8) if side in (0, 2) else Q(1, 16))
            assert spans[-1][1] == Q(127, 128)
            assert all(x[1] == y[0] for x, y in zip(spans, spans[1:]))
            for u, v, left, right in spans:
                if side == 0:
                    assert left == Q(7, 16) and (right == (4 if v <= Q(1, 4) else 6))
                else:
                    assert (
                        left == Q(3, 8)
                        and right == [None, Q(1, 2), 4, Q(43, 8), 2, Q(43, 8)][side]
                    )
    jets = compact_jets.tiles()
    assert len(set(jets)) == len(jets) == 1224
    assert set(jets) == {
        (n, i, j) for i in range(-7, -1) for j in range(17) for n in range(4, 16)
    }
    assert Q(2) ** -7 == Q(1, 128) and Q(2) ** -1 == Q(1, 2)
    assert 4 * 17 == 68
    print("PASS exact coverage of both tile grids")


def logs():
    def read(name):
        return Path(__file__).with_name(name).read_text().splitlines()

    print("Counts only, no integrations")

    def jet_audit(lines):
        trijet.audit(lines, trijet.tiles())

    for name, test in (
        ("compact_flow", compact_flow.audit),
        ("compact_jets", compact_jets.audit),
        ("trijet", jet_audit),
    ):
        lines = read(name + "_tiles.txt")
        test(lines)
        first = lines[0].split()
        bad_key = first.copy()
        bad_key[0] = "99" if name == "compact_flow" else "FAIL"
        bad_count = first.copy()
        bad_count[5 if name == "compact_flow" else -7] = "-1"
        for broken in (
            lines[:-1],
            lines + [lines[-1]],
            [" ".join(bad_key)] + lines[1:],
            [" ".join(bad_count)] + lines[1:],
        ):
            try:
                test(broken)
            except ValueError:
                continue
            raise AssertionError(f"Accepted invalid log for {name}")
    print("PASS rejected twelve malformed logs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    affine()
    margins()
    cover()
    logs()
