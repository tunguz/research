"""Replay the limiting-curve certificates and check the joins. See ends.md."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from subprocess import run
from sys import executable

import ends_bridge
import ends_passage
import tilt_offset


def joins():
    # Group by curve (0 for B, 1 for C+ and C-) and derivative test.
    bands = defaultdict(list)
    for face, a, b, test, count in tilt_offset.ranges():
        assert count > 0 and 0 < a < b
        bands[face, test].append((a, b))
    for face, start in enumerate((10, 10, 8, 6)):
        for n in range(start + 1, 23):
            for f, a, b in ends_passage.cells(face, n):
                assert f == face and 0 < a < b
                if f < 2:
                    bands[f, "-"].append((a, b))
                else:
                    bands[f - 2, "+"].append((1 / b, 1 / a))
    for n in range(20, 3, -1):
        for sign, a, b in ends_bridge.intervals(n):
            assert 0 < a < b and sign in (-1, 1)
            if sign < 0:
                bands[1, "-"].append((1 - b, 1 - a))
            else:
                bands[1, "+"].append((1 + a, 1 + b))

    def cover(face, test, a, b):
        intervals = sorted(bands[face, test])
        end = a
        for left, right in intervals:
            if left > end:
                break
            end = max(end, right)
        assert end >= b, (face, test, a, end, b)

    # The remaining tails are analytic estimates with the following
    # cutoffs in ends_vertex.md and ends_double.md.
    d = Q(1, 2**20)
    # Uniform dB/du where u = log((t-1)^2/t).
    assert (1 - d) / (2 - d) / 10 > Q(1, 21)
    v = Q(1, 2**19)
    assert (1 - v) / (1 + v) / 2 > Q(1, 21)
    cover(1, "-", Q(1, 2**21), 1 - d)
    cover(1, "+", 1 + d, 2**19)
    cover(0, "-", Q(1, 2**19), Q(7, 2))
    cover(0, "+", Q(15, 4), 2**17)
    cover(0, "convex", Q(7, 2), Q(15, 4))
    lo, hi = Q(7337, 2048), Q(7339, 2048)
    assert Q(7, 2) < lo < hi < Q(15, 4)
    cover(0, "-", lo - Q(1, 1024), lo)
    cover(0, "+", hi, hi + Q(1, 1024))
    print("PASS exact interval joins and minimum bracket", flush=True)


def replay(jobs):
    folder = Path(__file__).resolve().parent
    for name in (
        "ends_double",
        "ends_vertex",
        "tilt_offset",
        "ends_passage",
        "ends_bridge",
    ):
        opts = [] if name in ("ends_double", "ends_vertex") else ["--jobs", str(jobs)]
        print("Replaying", name, flush=True)
        run([executable, "-B", folder / (name + ".py"), *opts], check=True)
    print(
        "PASS all five numerical checks. Written arguments are in ends.md and its references."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--joins-only",
        action="store_true",
        help="check the interval partition only, skipping all numerical proofs",
    )
    args = parser.parse_args()
    joins()
    if not args.joins_only:
        replay(args.jobs)
