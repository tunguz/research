"""Check the positive-flux order-two cover, including its low-K residual."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from math import inf, nextafter
from pathlib import Path
import subprocess
import tempfile
import sys

import positive
import upper

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable Python assertions.")

LEVEL = ".00390625"
MODES = {
    "FULL": [],
    "SHORT": ["-DPC3461_UPPER_SHORT"],
    "TINY": ["-DPC3461_POS_TINY"],
    "PAIR": ["-DPC3461_POS_NODE"],
    "PHASE": ["-DPC3461_POS_NODE", "-DPC3461_POS_ANGLE", "-DPC3461_POS_PHASE"],
    "CAP": ["-DPC3461_POS_NODE", "-DPC3461_POS_ANGLE", "-DPC3461_POS_CAP"],
    "LITE": [
        "-DPC3461_POS_NODE",
        "-DPC3461_POS_ANGLE",
        "-DPC3461_POS_CAP",
        "-DPC3461_POS_LITE",
    ],
    "TAIL": ["-DPC3461_POS_CUT", "-DPC3461_POS_TAIL"],
    "SCALED": ["-DPC3461_POS_CUT", "-DPC3461_TWO_SCALED"],
}
MODES["AB"] = MODES["LITE"] + ["-DPC3461_TWO_SCALED", "-DPC3461_POS_AB"]
MODES["FAST"] = MODES["AB"] + ["-DPC3461_POS_FAST"]
MODES["LOWER"] = MODES["AB"] + ["-DPC3461_POS_LOWER"]
PAIRED = {"PAIR", "PHASE", "CAP", "LITE", "AB", "FAST", "LOWER"}
RESIDUAL = [
    tuple(map(int, l.split()))
    for l in (HERE / "pos_flux_open.txt").read_text().splitlines()
]


def constants():
    assert Q(float(LEVEL)) == Q(1, 256)
    assert Q(0.239) < Q(6, 25) and Q(0.142) < Q(1, 7)
    assert Q(32, 128) == Q(1, 4)
    # Flux test from next_sweeps.md.
    a = Q(95, 128)
    assert 3 * (1 - a) < 2 * a**3
    assert Q(3.14) < Q("3.1415")
    assert all(Q(float(q)) == q for q in [4, 4, 1, Q(1, 4), Q(1, 16)])
    assert Q(3.2) ** 2 > 10 and Q("2.83") ** 2 > 8
    # A strict binary64 comparison implies the same strict inequality
    # with the written decimal, even when the literal rounds inwards.
    for t in (
        ".16", ".26", ".40", ".54", ".80", "1.20",  # paired node
        ".18", ".24", ".60",  # fixed-slope test
        "2.2", "2.4", "2.6", ".8", ".7", ".6", "2.83", "1.6",  # barriers
    ):
        assert Q(nextafter(float(t), -inf)) < Q(t) < Q(nextafter(float(t), inf))
    for b, m in [("2", "1"), ("2.2", ".8"), ("2.4", ".7"), ("2.6", ".6")]:
        b, m = Q(b), Q(m)
        assert Q(2, 3) * ((2 - m) / b**2 + Q(1, 2)) * (2 + m - b**2 / 4) <= m
        assert Q(15, 2) * b - 13 + Q(3, 2) * m - Q(3, 4) * b**2 > 0
    assert Q(15, 2) * Q("2.83") - 19 > 0
    for b, k in [(Q("1.6"), Q(3, 4)), (Q(2), Q(7, 10))]:
        x = 2 - b * b / 4
        assert (1 + k) / 3 * (1 + (2 - k * x) / (4 - 2 * x)) <= k * (1 + k / 2)
        assert 2 + 12 * (k * x - 1) / b**2 > 0
    # Test the stronger mixed cap barriers by the exact polynomial from
    # neg_low_phase.md. Its quadratic is concave or decreasing on [0,X].
    for b, k in [(Q(1), Q(11, 16)), (Q(9, 8), Q(2, 3)), (Q(2), Q(5, 8))]:
        X = 2 - b**2 / 4
        c = k * (1 + k / 2)

        def f(x):
            d = 6 - (2 + k) * x
            return 3 * (2 - x) * c * (2 * d + c * x) - (1 + k) * d**2

        first = (f(1) - f(-1)) / 2
        second = f(1) + f(-1) - 2 * f(0)
        assert f(0) > 0 and f(X) > 0
        assert second <= 0 or first + X * second <= 0
    upper.check_order()
    upper.check_cone()
    positive.constants()


def records():
    covered, supplement = set(), set()
    rows = []
    leaves = hits = states = depth = pairs = 0
    for line in (HERE / "pos_flux.txt").read_text().splitlines():
        mode, *numbers = line.split()
        assert mode in MODES
        g, h, q, r, roots, split, bound, escape, node, cap, hit, level, work = map(
            int, numbers[:13]
        )
        assert len(numbers) == 13 + (mode in PAIRED)
        if mode in PAIRED:
            assert 0 <= int(numbers[13]) <= hit
            pairs += int(numbers[13])
        assert 0 <= g < h <= 32 and 0 <= q < r <= 86
        cells = {(i, j) for i in range(g, h) for j in range(q, r)}
        assert covered.isdisjoint(cells) and supplement.isdisjoint(cells)
        if mode == "LOWER":
            supplement.update(cells)
        else:
            covered.update(cells)
        assert roots == 56 * len(cells)
        assert min(split, bound, escape, node, cap, hit, level, work) >= 0
        assert level <= (72 if mode in ("AB", "FAST", "LOWER") else 43)
        assert roots + split == bound + escape + node + cap + hit
        leaves += roots + split
        hits += hit
        states += work
        depth = max(depth, level)
        rows.append((mode, numbers))
    todo = {(i, j) for i in range(32) for j in range(86)} - covered
    assert todo == {(i, j) for i, q, r in RESIDUAL for j in range(q, r)}
    assert all(i == 0 and 49 <= j < 55 for i, j in todo)
    assert supplement == todo
    if supplement:
        assert Q(1, 4096) * Q(10, 29) < Q(1, 10000)
        print(
            f"PASS {len(supplement)} supplemental squares at g>=1/4096, any exception requires K<1/10000"
        )
    assert len(todo) == sum(r - q for i, q, r in RESIDUAL)
    assert all(i == 0 and 49 <= q < r <= 55 for i, q, r in RESIDUAL)
    print(
        f"PASS {len(covered)} full positive-flux squares, {leaves} leaves, {hits} tangents including {pairs} pairs, {states} states, depth {depth}, {len(todo)} smaller subregions left to the first-node test"
    )
    return rows, todo


def consequences(data, todo):
    # Intersect the exact outstanding tilted runs in positive_boxes with
    # the remaining squares. Each run has interior in exactly one square.
    den = 2**21
    n = 0
    for header, runs in data:
        d = header[0]
        for i, j, a, b, start, stop in runs:
            if (i // 8, j // 8) not in todo:
                continue
            n += 1
            x, y = i % 8 - 4, j % 8 - 4
            lo = start * 256 + min(a * x, a * (x + d)) + min(b * y, b * (y + d))
            hi = stop * 256 + max(a * x, a * (x + d)) + max(b * y, b * (y + d))
            assert i + d <= 8 and j + d < 512
            g0, g1, q0, q1 = (Q(n, 1024) for n in (i, i + d, j, j + d))
            w0, w1 = Q(lo, den), Q(hi, den)
            p0, p1 = (1 - q1) * w0, (1 - q0) * w1
            d0, d1 = q0 * w0, q1 * w1
            assert Q(".76") < w0 <= w1 < Q(".86")
            assert Q(".95") < w0 + q0 / 2 <= w1 + q1 / 2 < Q("1.05")
            assert Q(".29") < d0 <= d1 < Q(".36")
            assert Q(".43") < p0 <= p1 < Q(".53")
            assert p0 - 2 * g1 * (1 - g1) > Q(".41")
            assert q0 * w1 - 2 * (1 - g0) * (p1 - g0) > -Q(".74")
            assert q1 - 2 * (1 - g1) * (1 - q1) < 0
            assert q1 * w0 - 2 * (1 - g1) * (p0 - g1) < -Q(".51")
            assert 2 * q0 * (1 - q0) * w0**2 > Q(5, 18)
            assert 2 * q1 * (1 - q1) * w1**2 < Q(10, 29)
            # K increases with g at fixed q and tilted coordinate.
            assert lo + 2 * min(a, 0) * (i + d) > 0
            h = stop * 256 + a * (x + d) + max(b * y, b * (y + d))
            assert 2 * g1 * q1 * (1 - q1) * Q(h, den) ** 2 < Q(1, 380)
    print(f"PASS w and K/g bounds on {n} remaining tilted runs")


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-pos-flux-") as folder:
        exes = {}
        for mode, flags in MODES.items():
            if not any(m == mode for m, _ in rows):
                continue
            exes[mode] = Path(folder) / mode
            subprocess.run(
                [
                    "clang++",
                    *positive.FLAGS,
                    *flags,
                    str(HERE / "pos_flux.cpp"),
                    "-o",
                    str(exes[mode]),
                ],
                check=True,
            )

        def run(row):
            mode, numbers = row
            out = subprocess.check_output(
                [str(exes[mode]), "1", *numbers[:4], "0", LEVEL], text=True
            )
            prefix = ["NODES", numbers[13]] if mode in PAIRED else []
            if out.split() != [*prefix, "PASS", *numbers[:13]]:
                raise RuntimeError("Inspect the differing subdivision", row, out)

        with ThreadPoolExecutor(jobs) as pool:
            # Start large panels first to reduce idle time near the end.
            list(pool.map(run, sorted(rows, key=lambda r: -int(r[1][12]))))
        print("PASS positive-flux interval replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument(
        "--records-only", action="store_true", help="skip interval integrations"
    )
    parser.add_argument(
        "--include-prerequisite",
        action="store_true",
        help="also rerun the interval integrations of positive.py",
    )
    args = parser.parse_args()
    assert 1 <= args.jobs <= 32
    if args.records_only and args.include_prerequisite:
        parser.error("--include-prerequisite requires interval integrations")
    if args.records_only:
        print(
            "Checking records and analytic constants only. No interval integrations will be run.",
            flush=True,
        )
    constants()
    print("Earlier positive-end cover before the flux refinements", flush=True)
    data = positive.read()
    positive.check(data)
    phase = positive.phase_records()
    jets = positive.jet_records(data)
    print("Refined positive-flux cover at 0 < K <= 1/256")
    rows, todo = records()
    consequences(data, todo)
    print("Paired right-end bounds", flush=True)
    for part in ("pos_flux_right.py", "neg_low_reverse.py"):
        flags = ["--records-only"] if args.records_only else ["--jobs", str(args.jobs)]
        subprocess.run([sys.executable, "-B", str(HERE / part), *flags], check=True)
    if not args.records_only:
        if args.include_prerequisite:
            positive.replay_jets(jets, args.jobs)
            positive.replay_phase(phase, args.jobs)
            positive.replay(data, args.jobs)
        replay(rows, args.jobs)
