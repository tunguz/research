"""Complete the four residual positive-end squares at order two.

See pinch.md. The positive-flux and negative-end sweeps are prerequisites.
"""

import argparse
import math
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy as sp

import pos_flux

HERE = Path(__file__).resolve().parent
LIMIT = ".0001220703125"
FLAGS = [*pos_flux.positive.FLAGS, *pos_flux.MODES["AB"], "-DPC3461_POS_PINCH"]
if not __debug__:
    raise RuntimeError("Use assertions.")


def constants():
    # G at a high left sample persists through the first W zero.
    # The energy inequality keeps b strictly above 1.9 on this segment.
    a, b, z = sp.symbols("a b z")
    energy = -b * (a + z) - a**2 + a * z - z**2
    upper = b**2 / 4 - 3 * b * a / 2 - 3 * a**2 / 4
    assert sp.expand(upper - energy - (z - (a - b) / 2) ** 2) == 0
    assert Q("1.88") < Q("1.9") and 6 * Q(".82") - 4 > Q("1.9") ** 2 / 4
    # The solver uses strict binary64 comparisons with each literal.
    for s in (".65", "2.35", ".17", ".14", ".82", "1.9"):
        lo = math.nextafter(float(s), -math.inf)
        hi = math.nextafter(float(s), math.inf)
        assert Q(lo) < Q(s) < Q(hi)
    # Small g implies small K in the outstanding positive-end rectangles.
    assert Q(float(LIMIT)) == Q(1, 8192)
    assert Q(10, 29) * Q(1, 4096) < Q(float(LIMIT))
    assert Q(1, 8192) < Q(1, 4096) < Q(float(pos_flux.LEVEL)) == Q(1, 256)
    # The full tilt on a fine rectangle is bounded by one as before.
    assert 128 * (Q(1, 16384) + Q(1, 4096)) < 1
    assert Q(0.21875) == Q(7, 32) < Q(0.296875) == Q(19, 64) < Q(".42")
    assert Q(1, 16384) < Q(0.000125) < Q(3, 16384)


def prior():
    rows, todo = pos_flux.records()
    pos_flux.consequences(pos_flux.positive.read(), todo)
    supplements = {
        (i, j)
        for mode, values in rows
        if mode == "LOWER"
        for g, h, q, r in [tuple(map(int, values[:4]))]
        for i in range(g, h)
        for j in range(q, r)
    }
    assert todo == supplements == {(0, j) for j in range(50, 54)}
    assert Q(2, 8192) == Q(1, 4096)
    assert Q(16, 2048) == Q(1, 128)
    return {
        (i, j) for _, n in todo for i in range(2) for j in range(16 * n, 16 * (n + 1))
    }


def records(target):
    used, rows = set(), []
    leaves = states = hits = first = second = depth = 0
    for line in (HERE / "pinch.txt").read_text().splitlines():
        parts = line.split()
        assert parts[0::2][:3] == ["FIRST", "NODES", "PASS"]
        early, late = int(parts[1]), int(parts[3])
        g, h, q, r, roots, split, bound, escape, node, end, hit, level, work = map(
            int, parts[5:]
        )
        assert h == g + 1 and r == q + 1 and roots == 56
        assert (g, q) not in used and (g, q) in target
        used.add((g, q))
        assert min(early, late, split, bound, escape, node, end, hit, level, work) >= 0
        assert early + late <= hit and level <= 72
        assert roots + split == bound + escape + node + end + hit
        leaves += roots + split
        hits += hit
        first += early
        second += late
        states += work
        depth = max(depth, level)
        rows.append((work, parts))
    assert used == target, sorted(target - used)
    print(
        f"PASS {len(used)} rectangles, {leaves} leaves, {hits} strict tests "
        f"including {first} first-node and {second} second-node tests, "
        f"{states} states, depth {depth}",
        flush=True,
    )
    return rows


def replay(rows, jobs):
    with tempfile.TemporaryDirectory(prefix="pc3461-order-two-") as folder:
        binary = Path(folder) / "pinch"
        subprocess.run(
            ["clang++", *FLAGS, str(HERE / "pos_flux.cpp"), "-o", str(binary)],
            check=True,
        )

        def run(row):
            _, parts = row
            result = subprocess.check_output(
                [str(binary), "1", *parts[5:9], "0", LIMIT], text=True
            )
            if result.split() != parts:
                raise RuntimeError(f"Different partition for {parts[5:9]}: {result}")

        with ThreadPoolExecutor(jobs) as pool:
            pending = [pool.submit(run, row) for row in sorted(rows, reverse=True)]
            for i, task in enumerate(as_completed(pending), 1):
                task.result()
                print(f"Replayed {i}/{len(rows)}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    assert 1 <= args.jobs <= 16
    constants()
    rows = records(prior())
    for part in ("pos_flux.py", "neg_low_first.py"):
        options = (
            ["--records-only"] if args.records_only else ["--jobs", str(args.jobs)]
        )
        subprocess.run([sys.executable, "-B", str(HERE / part), *options], check=True)
    if not args.records_only:
        replay(rows, args.jobs)
    print("PASS all four residual squares including the small-g sides")
