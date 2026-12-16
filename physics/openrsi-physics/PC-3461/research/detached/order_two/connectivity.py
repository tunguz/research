"""Join and check the interval covers for the full order-two angular theorem.

See README.md for the analytic implications. Use --records-only for a
quick audit or --jobs N for a fresh integration and upper disk replay.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys

import axis
import continuation
import neg_high
import pinch
import pos_flux
import upper

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
import angular_orders
import two_moment

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def join():
    # Use the actual binary64 endpoints passed to the solvers.
    small = Q(float(pos_flux.LEVEL))
    assert small == Q(float(neg_high.UPPER)) == Q(1, 256)
    bands = [
        continuation.RANGES["descending"],
        continuation.RANGES["ascending"],
        upper.BANDS["middle"],
        upper.BANDS["top"],
    ]
    end = small
    for left, right in bands:
        assert end == Q(float(left)) < Q(float(right))
        end = Q(float(right))
    k2 = angular_orders.seed(2)
    assert two_moment.cutoff < end < k2 == Q(197641728, 4750104241)
    assert angular_orders.TWO_ANGULAR_CUTOFF == 0
    assert not angular_orders.in_cap(Q(0), 2)
    print(f"PASS adjoining bands up to {end}, upper disk from {two_moment.cutoff}")

    # axis checks the exact complement. neg_low takes its j < 112 part.
    gaps = {
        (i, j) for a, b, c, d in axis.RESIDUAL for i in range(a, b) for j in range(c, d)
    }
    low = {(i, j) for i, j in gaps if j < 112}
    high = neg_high.squares()
    assert (len(low), len(high)) == (18, 48)
    assert low.isdisjoint(high) and gaps == low | high
    # pos_flux verifies the LOWER panels. pinch checks their complement.
    assert pinch.prior() == {(i, j) for i in range(2) for j in range(800, 864)}
    print("PASS negative-end partition and positive-end subdivision")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 17), metavar="N")
    args = parser.parse_args()
    opts = ["--records-only"] if args.records_only else ["--jobs", str(args.jobs)]
    python = [sys.executable, "-B"]
    parts = (
        "upper",
        "positive",
        "continuation",
        "axis",
        "neg_low",
        "neg_high",
        "pinch",
    )
    for name in parts:
        print(f"Checking {name}", flush=True)
        subprocess.run(
            [*python, str(HERE / (name + ".py")), *opts], cwd=ROOT, check=True
        )
    if args.jobs:
        subprocess.run([*python, "two_moment.py"], cwd=ROOT, check=True)
    join()
    scope = "records only, no integrations" if args.records_only else "full replay"
    print(f"PASS order-two covers for 0 < K < K_2 ({scope})")
