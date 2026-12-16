"""Verify order-two left (negative W) sweeps on the flux-selected end."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

import bridge
import next_verify


HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")


def constants():
    next_verify.constants()
    bridge.constants()
    assert Q(".00390625") == Q(1, 256) == Q(float(".00390625"))
    assert 112 == 128 * Q(7, 8)
    for x in (".17", ".14", ".48", ".65", ".85", ".025", "1.7", "2.35", "2.4", "2.83"):
        assert Q(nextafter(float(x), -inf)) < Q(x) < Q(nextafter(float(x), inf))
    assert Q(0.29) < Q(0.334) < Q(0.42)
    assert (Q("2.5") ** 2 + 4) / 12 > Q(".85")
    assert 6 * Q(".85") - 4 > Q("1.7") ** 2 / 4
    # Barrier for j on the final phase with U,V<0.
    c = Q(12, 5)
    assert -10 + Q(5, 2) * c < 0
    assert -10 + 3 * c + 2 * c / Q("1.5") ** 2 < 0
    b, g, u, v, j = sp.symbols("b G U V j")
    ud = g * v - b * u
    vd = Q(3, 2) * b * v - 10 * u
    expr = ((vd * u - v * ud) / u**2).subs(v, j * u)
    assert sp.cancel(expr - (-10 + Q(5, 2) * b * j - g * j**2)) == 0
    # The post-node parabola, with distance in units of sqrt(Q) at the sample.
    a, x = sp.symbols("A x")
    assert (
        sp.cancel(
            g + a * x + u * x**2 / 2 - (g - a**2 / (2 * u)) - (a + u * x) ** 2 / (2 * u)
        )
        == 0
    )
    print("PASS left flux, unrestricted return, node and final ratio comparisons")


def records():
    seen = set()
    rows = []
    leaves = hits = conditional = gates = states = depth = 0
    it = iter((HERE / "axis.txt").read_text().splitlines())
    for line in it:
        header = ""
        gate = extra = 0
        if line.startswith("BRIDGE "):
            header = line + "\n"
            extra, gate = map(int, line.split()[1:])
            line = next(it)
        label, *numbers = line.split()
        assert label == "PASS"
        g, h, q, r, roots, splits, initial, escape, bad, end, hit, n, steps = map(
            int, numbers
        )
        assert 0 <= g < h <= 112 and 0 <= q < r <= 128
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert seen.isdisjoint(cells)
        seen.update(cells)
        assert roots == len(cells) * 56
        assert min(splits, initial, escape, bad, end, hit, n, steps, extra, gate) >= 0
        assert initial + escape + bad + end + hit == roots + splits
        assert n <= 43 and extra <= bad and gate <= hit
        leaves += roots + splits
        hits += hit - gate
        conditional += extra
        gates += gate
        states += steps
        depth = max(depth, n)
        rows.append((bool(header), numbers[:4], header + line))
    remaining = {(i, j) for i in range(112) for j in range(128)} - seen
    expected = {
        (i, j) for g, h, q, r in RESIDUAL for i in range(g, h) for j in range(q, r)
    }
    assert remaining == expected, sorted(remaining)
    assert all(i < 3 and j >= 83 for i, j in remaining)
    assert all((j < 95 and i < 2) or j >= 112 for i, j in remaining)
    doc = (
        (HERE / "axis.md")
        .read_text()
        .split("<!-- coverage -->")[1]
        .split("## Common exclusions")[0]
    )
    assert f"{len(seen):,} of 14,336 squares" in doc
    for count in (leaves, hits, conditional, gates, states):
        assert f"{count:,}" in doc
    expected_rows = []
    for i in range(4):
        pieces = [f"{q}–{r}" for g, h, q, r in RESIDUAL if g == i]
        if pieces:
            expected_rows.append(f"| {i}–{i+1} | {', '.join(pieces)} |")
    assert expected_rows == [
        line for line in doc.splitlines() if line.startswith("| ") and line[2].isdigit()
    ]
    assert all(g < 3 and h == g + 1 and 0 <= q < r <= 128 for g, h, q, r in RESIDUAL)
    print(
        f"PASS left {len(seen)} squares, {leaves} leaves, {hits} direct derivatives,"
        f" {conditional} exclusions using the right sweep, {gates} left cuts,"
        f" {states} sampled states, maximum depth {depth}, {len(remaining)} residual squares",
        flush=True,
    )
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip adaptive integrations"
    )
    parser.add_argument(
        "--left-only", action="store_true", help="use recorded right sweep"
    )
    parser.add_argument(
        "--cell",
        type=int,
        nargs=2,
        metavar=("G", "Q"),
        help="run a single left square indexed by its lower corner, using the node test",
    )
    parser.add_argument(
        "--direct", action="store_true", help="use only the direct test for --cell"
    )
    args = parser.parse_args()
    if args.direct and args.cell is None:
        parser.error("--direct requires --cell")
    if args.cell and args.records_only:
        parser.error("--cell runs integrations")
    assert 1 <= args.jobs <= 16
    constants()
    bridge.records()
    rows = records()
    if args.records_only:
        return
    if not args.left_only and not args.cell:
        subprocess.run(
            [sys.executable, "-B", str(HERE / "bridge.py"), "--jobs", str(args.jobs)],
            check=True,
        )
    with tempfile.TemporaryDirectory(prefix="two-axis-") as folder:
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
        bins = [Path(folder) / name for name in ("plain", "bridge")]
        for use, exe in enumerate(bins):
            macro = ["-DPC3461_TWO_BRIDGE"] if use else []
            subprocess.run(
                ["clang++", *flags, *macro, str(HERE / "axis.cpp"), "-o", str(exe)],
                check=True,
            )

        if args.cell:
            i, j = args.cell
            assert 0 <= i < 112 and 0 <= j < 128
            subprocess.run(
                [
                    str(bins[not args.direct]),
                    str(args.jobs),
                    *map(str, (i, i + 1, j, j + 1)),
                    "0",
                    ".00390625",
                ],
                check=True,
            )
            return

        def run(row):
            use, inputs, expected = row
            result = subprocess.check_output(
                [str(bins[use]), "1", *inputs, "0", ".00390625"], text=True
            ).strip()
            print(result, flush=True)
            if result != expected:
                raise RuntimeError("Subdivision differs from record, inspect result")

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(run, rows))


RESIDUAL = [
    (0, 1, 84, 90),
    (0, 1, 112, 128),
    (1, 2, 83, 95),
    (1, 2, 112, 128),
    (2, 3, 112, 128),
]
if __name__ == "__main__":
    main()
