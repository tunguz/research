"""Check the positive order-one end sweeps at 0 < K <= 1/1024. See next_sweeps.md."""

import argparse
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import subprocess
import tempfile

import sympy as sp

import verify_negative
import verify_one


HERE = Path(__file__).resolve().parent
HIGH = ".0009765625"
if not __debug__:
    raise RuntimeError("Use assertions")


def cap():
    # Differentiate the fixed-b right cap in y = -log t independently.
    G, a, d, h, t = sp.symbols("G a d h t")
    C = 6 * G - 2
    H = 1 - 2 * C * t
    S = 2 * C + G * h
    rhs = (
        sp.Matrix(
            [
                -t * a,
                -t * (C * a + d),
                -t * S * d,
                10 + 3 * h - t * C * h + t * G * h**2,
            ]
        )
        / H
    )
    expected = sp.Matrix(
        [
            [-12 * t**2 * a / H**2, -t / H, 0, 0],
            [-t * (6 * a + 12 * t * d) / H**2, -t * C / H, -t / H, 0],
            [-t * d * (12 + h + 4 * t * h) / H**2, 0, -t * S / H, -t * G * d / H],
            [
                t * (120 + 30 * h + h**2 + 4 * t * h**2) / H**2,
                0,
                0,
                3 + t * (5 * C + 2 * G * h) / H,
            ],
        ]
    )
    assert (rhs.jacobian([G, a, d, h]) - expected).applyfunc(sp.cancel).is_zero_matrix

    def exp_upper(x):
        return sum(x**j / factorial(j) for j in range(4)) + x**4 / (24 * (1 - x / 5))

    assert Q(1, 2) ** 3 == Q(1, 8)
    assert 6 * Q(3, 4) - 2 == Q(5, 2)
    assert 1 - Q(2, 16) * Q(5, 2) == Q(11, 16)
    ea = Q(157, 125)
    assert exp_upper(Q(5, 22)) < ea
    for g, p in [(Q(1, 5), Q(16, 3)), (Q(1, 4), Q(25, 8)), (Q(1, 2), Q(2))]:
        assert g + Q(2, 5) * p * (ea - 1) < Q(3, 4)
    assert 9 * Q(3, 4) - 4 == Q(11, 4)
    assert Q(32, 3) * exp_upper(Q(1, 4)) < 14
    assert Q(16, 3) * ea < 7 and (Q(1, 2) + Q(14, 11)) * ea < 7
    # alpha >= 3 + t(22G-10)/H, increasing in G.
    assert sp.expand(22 * H + 12 * t * (22 * G - 10)) == 22 - 32 * t
    assert 3 - Q(10, 20) == Q(5, 2)
    # The beta numerator is increasing in h on [-4,-3] and positive.
    assert 30 - 2 * 4 * Q(5, 4) > 0
    assert 120 - 30 * 3 + 9 * Q(5, 4) <= 43
    assert Q(5, 2) - Q(43 * 16, 121 * 12) > 2
    assert Q(12, 11) + Q(84, 121) < 2
    assert (Q(60, 11) + Q(16 * 42 + 12 * 14, 121)) / 12 < 2
    assert (Q(120 + 126, 11) + Q(16 * 14 * 9, 121)) / 30 < 2
    print("PASS unrestricted positive right-cap variation bound")


def constants():
    verify_one.check_constants()
    verify_negative.constants()
    cap()
    assert Q(float(HIGH)) == Q(1, 1024)
    assert Q(64, 128) == Q(1, 2) and Q(2, 3) < Q(86, 128)
    peak = Q(95, 128)
    assert Q(0.7421875) == peak > Q(2, 3)
    assert 3 * (1 - peak) < 2 * peak**3
    # The tiny square uses the same z cover with 160 finer intervals.
    cuts = [-1] + [Q(i, 32) for i in range(49)]
    cuts += [Q(3, 2) + Q(i, 64) for i in range(1, 161)] + [16, 49]
    assert len(cuts) == 212 and cuts[-3] == 4
    assert all(x < y for x, y in zip(cuts, cuts[1:]))
    print("PASS selected-end peak threshold and small-square mesh")


def records(panel):
    # A closed cell is identified by the integer coordinates of its lower corner.
    required = {(i, j) for i in range(64) for j in range(86)}
    if panel == "flux":
        required -= {(0, j) for j in range(44, 58)}
    else:
        assert panel == "node"
        required -= {(i, 0) for i in range(4)}
    seen = set()
    rows = []
    leaves = tangents = states = depth = 0
    for row in (HERE / f"next_{panel}.txt").read_text().splitlines():
        label, *nums = row.split()
        assert label == "PASS"
        g, h, q, r, roots, split, bound, escape, node, end, hit, level, work = map(
            int, nums
        )
        assert 0 <= g < h <= 64 and 0 <= q < r <= 86
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert seen.isdisjoint(cells)
        seen.update(cells)
        tiny = (0, 0) in cells
        if tiny:
            assert cells == {(0, 0)} and panel == "flux"
        assert roots == len(cells) * (211 if tiny else 56)
        assert min(split, bound, escape, node, end, hit, level, work) >= 0
        assert level <= 43 and roots + split == bound + escape + node + end + hit
        if panel == "flux":
            assert g >= 1 or h == 1
            if tiny or g >= 1:
                assert hit == 0
        leaves += roots + split
        tangents += hit
        states += work
        depth = max(depth, level)
        rows.append((nums[:4], row, tiny))
    assert seen == required
    print(
        f"PASS {panel}, {len(seen)} squares, {leaves} leaves, {tangents} tangent "
        f"tests, {states} states, maximum depth {depth}",
        flush=True,
    )
    return rows


def replay(panel, rows, jobs):
    with tempfile.TemporaryDirectory(prefix=f"pc3461-{panel}-") as folder:
        for inputs, expected, tiny in rows:
            exe = Path(folder) / ("tiny" if tiny else panel)
            if not exe.exists():
                flags = (
                    "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math "
                    "-pthread -DPC3461_ONE_POSITIVE -DPC3461_ONE_NEXT"
                ).split()
                if panel == "flux":
                    flags.append("-DPC3461_ONE_FLUX")
                if tiny:
                    flags.append("-DPC3461_ONE_TINY")
                subprocess.run(
                    ["clang++", *flags, str(HERE / "one.cpp"), "-o", str(exe)],
                    check=True,
                )
            result = subprocess.check_output(
                [str(exe), str(jobs), *inputs, "0", HIGH], text=True
            ).strip()
            print(result, flush=True)
            if result != expected:
                raise RuntimeError("Subdivision differs from record, inspect result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--panel", choices=("flux", "node", "both"), default="both")
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integration"
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    constants()
    for panel in ["flux", "node"] if args.panel == "both" else [args.panel]:
        rows = records(panel)
        if not args.records_only:
            replay(panel, rows, args.jobs)


if __name__ == "__main__":
    main()
