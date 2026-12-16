"""Join the order-three interval proofs to the disk near resonance.

See README.md. --records-only does not repeat any integrations.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys

import flux
import lowzero
import middle
import next43

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
import angular_orders
import three_wide

if not __debug__:
    raise RuntimeError("Enable assertions.")

PYTHON = [sys.executable, "-B"]


def endpoints(name, keys):
    # Different orders use modules of the same name. Keep their imports separate.
    values = subprocess.check_output(
        [*PYTHON, "-c", f"from {name} import {keys}\nprint({keys})"],
        cwd=HERE,
        text=True,
    )
    return tuple(Q(float(x)) for x in values.split())


def join():
    start = angular_orders.THREE_ANGULAR_CUTOFF
    low, join_at = (Q(float(x)) for x in lowzero.UPPER)
    first, second = (Q(float(x)) for x in lowzero.BRIDGE)
    a, b = (Q(float(x)) for x in next43.UPPER)
    assert tuple(Q(float(x)) for x in next43.FINER) == (Q(1, 4096), a)
    assert start == 0 < Q(1, 4096) < a == Q(1, 2048) < b == first == Q(1, 1024)
    assert first < second == low == Q(1, 512)
    assert join_at == Q(1, 256)
    assert tuple(map(Q, lowzero.INNER)) == (first, join_at)
    low, end = (Q(float(x)) for x in flux.NARROW)
    assert join_at == low < end == Q(1, 128)
    names = ("octave", "lower", "sixth", "middle", "wing")
    for name in names:
        a, b = (Q(float(x)) for x in middle.BANDS[name])
        assert a == end < b
        end = b
    assert set(middle.BANDS) == set(names)
    neg, split, hi_neg = endpoints("negative", "LOW, SPLIT, HIGH")
    pos, hi_pos = endpoints("positive", "LOW, HIGH")
    assert Q(float(middle.BANDS["wing"][0])) == neg == Q(1, 32)
    assert split == pos == end == Q(5, 128)
    k = angular_orders.seed(3)
    eps = three_wide.eps
    assert k == Q(1803860928, 42180533641) and eps == Q(11, 696200)
    # exp(eps) > 1+eps, so each actual binary64 endpoint overlaps the disk.
    for h in (hi_neg, hi_pos):
        assert end < k / (1 + eps) < h < k
    assert start == k * (1 - angular_orders.cap_width(3)) == 0
    assert not angular_orders.in_cap(start, 3)
    assert angular_orders.in_cap(Q(1, 10**100), 3)
    print(f"PASS both signs on (0, {min(hi_neg, hi_pos)}], overlapping the disk")


def totals():
    # Each driver has checked its own record format. The last nine counters
    # are common to all formats, including rows that omit the PASS label.
    panels = leaves = tests = states = 0
    for name in (*middle.BANDS, "corner", "positive", "negative", "negative_middle"):
        for line in (HERE / (name + ".txt")).read_text().splitlines():
            roots, splits, _, _, _, _, hit, _, work = map(int, line.split()[-9:])
            panels += 1
            leaves += roots + splits
            tests += hit
            states += work
    assert (panels, leaves, tests, states) == (27814, 125758189, 18248545, 11744504775)
    print(
        f"PASS middle and upper bands, {panels} panels, {leaves} leaves, "
        f"{tests} strict tests, {states} states"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    args = parser.parse_args()
    opts = ["--records-only"] if args.records_only else ["--jobs", str(args.jobs)]
    join()
    for name in ("reversal", "positive", "negative", "middle", "next43"):
        print(f"Checking {name}", flush=True)
        flags = [] if name == "reversal" else opts
        subprocess.run(
            [*PYTHON, str(HERE / (name + ".py")), *flags], cwd=ROOT, check=True
        )
    totals()
    if args.jobs:
        subprocess.run(
            [*PYTHON, "five_jacobi.py", "--order", "3", *opts], cwd=ROOT, check=True
        )
        for name in ("three_operators", "all_attachment", "three_wide"):
            subprocess.run([*PYTHON, name + ".py"], cwd=ROOT, check=True)
    scope = "records only, no integrations" if args.records_only else "full replay"
    print(f"PASS joined order-three angular covers ({scope})")
