"""Audit and replay the small-K order-three covers in the flux orientation."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp
import crossing
import middle
import orient_energy
import orient_return
import reversal

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled.")

HERE = Path(__file__).resolve().parent
INTERVAL = ("0", ".0078125")
NARROW = (".00390625", INTERVAL[1])
BOTTOM = (INTERVAL[0], NARROW[0])
BASE = ["-DPC3461_THREE_CURVATURE", "-DPC3461_THREE_FLUX"]
CROSS = BASE + ["-DPC3461_THREE_CROSS"]
CAP = CROSS + ["-DPC3461_THREE_" + x for x in ("EARLY", "ENERGY", "LATE")]
SHORT = CAP + ["-DPC3461_THREE_SHORT"]
FLAGS = {
    "flux": BASE,
    "cross": CROSS,
    "rise": CROSS + ["-DPC3461_THREE_RISE"],
    "strip": CROSS + ["-DPC3461_THREE_STRIP"],
    "short": SHORT,
    "scaled": SHORT + ["-DPC3461_TWO_SCALED"],
    "section": CAP + ["-DPC3461_THREE_SECTION", "-DPC3461_TWO_SCALED"],
}
FLAGS["edge"] = FLAGS["section"] + ["-DPC3461_THREE_EDGE"]

# Panels, leaves, fixed-K derivative tests, states, depth.
TOTALS = {
    "outer": (1728, 7371470, 0, 434734348, 17),
    "sides": (270, 6596654, 0, 442095526, 19),
    "strip": (882, 4094364, 0, 286222933, 17),
    "regular": (392, 7423369, 321064, 635394426, 31),
    "extra": (88, 5272406, 1365668, 595955220, 41),
    "narrow": (150, 10619263, 976393, 1041056030, 42),
    "bottom": (30, 2077885, 473065, 204539029, 26),
    "tiny": (70, 76295, 0, 5005268, 17),
}


def constants():
    middle.constants()
    reversal.constants()
    crossing.constants()
    orient_energy.checks()
    orient_return.checks()
    assert tuple(Q(float(x)) for x in NARROW) == (Q(1, 256), Q(1, 128))
    assert tuple(Q(float(x)) for x in BOTTOM) == (0, Q(1, 256))
    assert INTERVAL[1] == middle.BANDS["octave"][0]
    assert (Q(0.6875), Q(0.9375)) == (Q(11, 16), Q(15, 16))
    assert (1 / Q(0.375), 1 / Q(0.09375)) == (Q(8, 3), Q(32, 3))
    assert Q(32, 3) * Q(3, 4096) == Q(1, 128) < Q(8, 3) / 256
    assert Q(11, 16) * (1 - Q(124, 128)) == Q(11, 512)
    assert Q(11, 16) * Q(26, 128) == Q(143, 1024)
    assert tuple(map(lambda x: Q(float(x)), INTERVAL)) == (0, Q(1, 128))
    assert 96 == 128 * Q(3, 4)
    g, w, q = sp.symbols("g w q")
    q0 = 2 * (1 - g) * (1 - g / w) / (3 - 2 * g)
    curvature = q * w - 2 * (1 - g) * ((1 - q) * w - g)
    assert sp.cancel(curvature - (3 - 2 * g) * w * (q - q0)) == 0
    assert [int(128 * q0.subs({g: Q(i, 128), w: Q(11, 16)})) for i in range(1, 6)] == [
        84,
        82,
        81,
        80,
        79,
    ]
    assert [int(128 * q0.subs({g: Q(i, 128), w: Q(15, 16)})) for i in range(5)] == [
        85,
        84,
        83,
        82,
        81,
    ]
    assert Q(11, 512) - Q(2, 128) == Q(3, 512)
    # Algebra of the first contact. r, z, a are evaluated at H=h.
    r, z, a, G, A, U, V, b, h, L, K = sp.symbols("r z a G A U V b h L K")
    energy = r * (a + z) - a * a + a * z - z * z
    assert (
        sp.expand(
            energy
            - (r * r / 4 + 3 * r * z / 2 - 3 * z * z / 4 - (a - (r + z) / 2) ** 2)
        )
        == 0
    )
    assert (
        sp.expand(4 * (8 * G - 4 + L) - (12 * G - 4) - 20 * (G - Q(3, 5) + L / 5)) == 0
    )
    assert (
        sp.expand(4 * (8 * G - 4 + L) - r * r - 32 * (G - (16 + r * r) / 32 + L / 8))
        == 0
    )
    # Rise test. The same energy, now maximized in z.
    E = r**2 / 4 + 3 * r * a / 2 - 3 * a**2 / 4
    assert sp.expand(energy - E + (z - (r + a) / 2) ** 2) == 0
    assert sp.expand(energy.subs(z, r) - 2 * r * a + a**2) == 0
    assert sp.expand(energy.subs(z, r) - energy.subs(z, 0) - r * a) == 0
    assert sp.expand(K / 2 - 64 * K**2 - K * (1 - 128 * K) / 2) == 0
    H = G * (2 * G * (1 - G) + r * A + U) - A * A
    S = (
        H.diff(G) * A
        + H.diff(r) * (6 * G - 2 - r * r / 2)
        + H.diff(A) * (U + r * A / 2)
        + H.diff(U) * (r * U + G * V)
    )
    assert sp.expand(S - (2 * G * (A + r * U) + G * G * V - A * U)) == 0
    # Terminal Riccati equation with h = bV/U.
    hs = (
        (b * b / 2 + 2 - 6 * G) * V / U
        + b * (3 * b * V / 2 - 10 * U) / U
        - b * V * (G * V - b * U) / U**2
    )
    assert (
        sp.cancel(
            hs.subs(V, h * U / b) / b - (3 * h - 10 + h * (2 - (6 + h) * G) / b**2)
        )
        == 0
    )
    print("PASS flux signs, first contact, warp and final-mode comparison identities")


def rectangle(i0, i1, j0=26, j1=124):
    return {(i, j) for i in range(i0, i1) for j in range(j0, j1)}


DOMAINS = {
    "outer": rectangle(9, 96, 0, 128),
    "sides": rectangle(0, 9, 0, 128) - rectangle(0, 9),
    "strip": rectangle(0, 9),
    "regular": rectangle(5, 9),
}


def records(region):
    seen = set()
    rows = []
    states = leaves = tests = depth = 0
    for line in (HERE / (region + ".txt")).read_text().splitlines():
        mode, *data = line.split()
        assert mode in FLAGS
        i, h, j, k, roots, splits, bound, escape, node, cap, hit, level, work = map(
            int, data
        )
        assert 0 <= i < h <= 96 and 0 <= j < k <= 128
        panel = rectangle(i, h, j, k)
        assert not (seen & panel)
        seen.update(panel)
        assert 56 * len(panel) == roots
        assert min(splits, bound, escape, node, cap, hit, level, work) >= 0
        assert bound + escape + node + cap + hit == roots + splits
        if region in ("outer", "sides", "strip"):
            # A derivative test never suffices for a parameter exclusion.
            assert hit == 0
        assert (mode == "strip") == (region == "strip")
        if region == "sides" and i < 2 and j == 127:
            assert mode == "rise"
        elif region == "extra":
            assert mode == "section"
        elif region in ("bottom", "tiny"):
            assert mode == "edge"
        elif region == "narrow":
            assert mode in ("cross", "short", "scaled", "section", "edge")
        elif region == "regular":
            assert mode in ("flux", "section")
        elif region in ("outer", "sides"):
            assert mode == "flux"
        assert level <= 48 and work <= 200 * (roots + 2 * splits)
        leaves += roots + splits
        tests += hit
        depth = max(depth, level)
        states += work
        rows.append((work, mode, data))
    if region in DOMAINS:
        assert seen == DOMAINS[region]
    else:
        assert len(seen) == len(rows)
        assert seen <= (rectangle(0, 3) if region == "tiny" else rectangle(1, 5))
    assert (len(rows), leaves, tests, states, depth) == TOTALS[region]
    print(
        f"PASS {region}, {len(seen)} squares, {leaves} leaves, "
        f"{tests} strict tests, {states} states, depth {depth}",
        flush=True,
    )
    return rows


def residual(covers):
    """Reconstruct the two exact complements in units of 1/128."""

    def cells(name):
        return {(int(d[0]), int(d[2])) for _, _, d in covers[name]}

    extra = cells("extra")
    assert extra <= rectangle(4, 5)
    rest = rectangle(0, 5) - extra
    assert cells("narrow") <= rest - rectangle(0, 1)

    # Concavity gives the minimum of q(1-q) at one of the endpoints.
    # The bound on w is strict, so equality of this lower bound also suffices.
    def above(i, j):
        return 2 * Q(i, 128) * Q(11, 16) ** 2 * min(
            Q(y * (128 - y), 128**2) for y in (j, j + 1)
        ) >= Q(1, 256)

    high = {(i, j) for i, j in rest if above(i, j)}
    assert high & rectangle(3, 4) == rectangle(3, 4, 30, 98)
    assert cells("bottom") <= (rest - high) & rectangle(3, 4)
    left = [rest - high - cells("bottom"), rest - rectangle(0, 1) - cells("narrow")]
    # The first row cannot meet K >= 1/256 since 128g > 4/3 there.
    recorded = [set(), set()]
    for line in (HERE / "coarse.txt").read_text().splitlines():
        band, i, a, b = map(int, line.split())
        assert band in (0, 1) and 0 <= i < 5 and 26 <= a < b <= 124
        run = rectangle(i, i + 1, a, b)
        assert not (recorded[band] & run)
        recorded[band].update(run)
    assert left == recorded
    assert left[1] == (
        rectangle(1, 2, 41, 81)
        | rectangle(2, 3, 35, 70)
        | rectangle(2, 3, 71, 100)
        | rectangle(3, 4, 69, 109)
        | rectangle(4, 5, 78, 88)
    )
    assert [len(sq) for sq in left] == [294, 154]
    assert extra == rectangle(4, 5) - rectangle(4, 5, 78, 88)
    assert left[0] == rectangle(0, 3)
    assert cells("bottom") == rectangle(3, 4) - rectangle(3, 4, 30, 98)
    assert all(j < 81 for i, j in left[1] if i == 1)
    # A stationary match in row 1 of the upper half must have lambda < 0.
    for m, squares in enumerate(left):
        pos = sum(j <= (85, 84, 83, 82, 81)[i] for i, j in squares)
        neg = sum(j >= (84, 82, 81, 80, 79)[i] for i, j in squares)
        assert (pos, neg) == [(177, 125), (106, 57)][m]
        print(
            f"Coarse band {m} after sign restrictions, at most {pos} positive and {neg} negative squares"
        )
    print(
        f"PASS coarse complements, {len(left[0])} below 1/256 and "
        f"{len(left[1])} from 1/256 to 1/128",
        flush=True,
    )
    return left


def audit():
    constants()
    assert DOMAINS["outer"] | DOMAINS["sides"] | DOMAINS["strip"] == rectangle(
        0, 96, 0, 128
    )
    assert DOMAINS["strip"] - DOMAINS["regular"] == rectangle(0, 5)
    covers = {region: records(region) for region in TOTALS}
    return covers, residual(covers)


def replay(covers, jobs):
    intervals = {"narrow": NARROW, "bottom": BOTTOM, "tiny": BOTTOM}
    for region, rows in covers.items():
        middle.replay(
            region,
            rows,
            jobs,
            modes=FLAGS,
            interval=intervals.get(region, INTERVAL),
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--records-only", action="store_true")
    p.add_argument("--jobs", type=int, default=8)
    args = p.parse_args()
    assert 1 <= args.jobs <= 32
    covers, _ = audit()
    if not args.records_only:
        replay(covers, args.jobs)
