"""Check the 43 residual columns in order three. See next43.md."""

import argparse
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

import band
import center43
import first43
import flux
import lowhigh
import lowest
import negative43
import right43
import second43
import second43after

if not __debug__:
    raise RuntimeError("Enable assertions.")

HERE = Path(__file__).resolve().parent
UPPER = (".00048828125", ".0009765625")
LOWER = ("0", UPPER[0])
FINER = (".000244140625", UPPER[0])
SMALL = Q(21175, 2**37)
EXTRA = "center43_join.txt"


def panels(base, part, interval):
    rows = lowhigh.inputs(
        "next43_" + part + ".txt", intervals=(interval,), columns=base
    )
    assert all(r[1] == "strong" for r in rows)
    return rows, {r[2:4] for r in rows}


def last_columns(left):
    recorded = set()
    for line in (HERE / "pre_negative43.txt").read_text().splitlines():
        m, i, a, b = map(int, line.split())
        assert m == i == 0 and 45 <= a < b <= 101
        block = flux.rectangle(0, 1, a, b)
        assert not recorded & block
        recorded.update(block)
    assert recorded == left, (sorted(left - recorded), sorted(recorded - left))
    positive = {j for i, j in left if j <= 85}
    negative = {j for i, j in left if j >= 84}
    assert not positive and negative == {98, 99}
    assert not positive & negative
    assert min(angular_floor(j) for _, j in left) == Q(21175, 2**17) > Q(5, 31)
    assert Q(98, 128) > Q(2, 3)
    assert 2 * Q(98 * 30, 128**2) * Q(15, 16) ** 2 < Q(1, 3)
    print(
        f"PASS before the last refinement at 0<K<1/4096, {len(left)} columns, "
        f"at most {len(positive)} positive and {len(negative)} negative"
    )


def angular_floor(j):
    # K/g = 2q(1-q)w^2, w>11/16. The minimum in q is at an endpoint.
    return 2 * min(Q(x * (128 - x), 128**2) for x in (j, j + 1)) * Q(11, 16) ** 2


def check(jobs=None):
    base = lowest.check(jobs)
    # The central panels inherit the first reverse-node comparison.
    # This also checks the extended quadratic form used at node two.
    opts = ["--jobs", str(jobs)] if jobs else ["--records-only"]
    subprocess.run([sys.executable, "-B", "zerolimit.py", *opts], cwd=HERE, check=True)
    assert base == flux.rectangle(0, 1, 45, 62) | flux.rectangle(0, 1, 75, 101)
    cut = Q(1, 2048)
    assert tuple(Q(float(x)) for x in UPPER) == (cut, Q(1, 1024))
    assert tuple(Q(float(x)) for x in LOWER) == (0, cut)
    top, complete = panels(base, "band", UPPER)
    bottom, lower = panels(base, "bottom", LOWER)
    assert complete == base
    print("PASS every one of the 43 squares on [1/2048,1/1024], both signs")
    counts = band.totals(("next43_band", "next43_bottom"))
    assert counts == (812, 26052726, 5089459, 4000993738, 38)
    print(
        f"PASS weighted panels, {counts[0]} panels, {counts[1]} leaves, "
        f"{counts[2]} strict tests, {counts[3]} states, depth {counts[4]}"
    )
    first = first43.records()
    heights = center43.records()
    assert set(heights) == set(range(75, 86))
    assert all(angular_floor(j) > Q(5, 24) for j in heights)
    ceilings = {j: g * angular_floor(j) for j, g in heights.items()}
    center = {(0, j) for j, bound in ceilings.items() if bound >= cut}
    assert min(ceilings.values()) >= Q(7, 2**18)
    print("PASS central columns through 1/2048:", sorted(j for _, j in center))
    right = right43.records()
    far = second43.check(jobs)
    assert min(far.values()) >= Q(1, 2**20)
    assert min(g * angular_floor(j) for j, g in far.items()) >= SMALL
    left = band.partition(base, [first, center, right, lower])
    assert left == {(0, j) for j in heights.keys() | far.keys()} - center
    assert tuple(Q(float(x)) for x in FINER) == (Q(1, 4096), cut)
    finer, covered = panels(base, "finer", FINER)
    assert covered == flux.rectangle(0, 1, 77, 82) | {(0, 98), (0, 99)}
    assert left <= covered
    assert band.totals(("next43_finer",)) == (160, 4195181, 977404, 767873226, 35)
    print("PASS all remaining squares on [1/4096,1/2048], both signs")
    high = center43.bottom(extra=EXTRA)
    assert set(high) == set(heights)
    assert all(high[j] >= heights[j] for j in heights)
    left -= {(0, j) for j, g in high.items() if angular_floor(j) * g >= Q(1, 4096)}
    assert left == {(0, 98), (0, 99)}
    print(f"PASS both signs at 0<K<={SMALL}, all positive-sign matches through 1/1024")
    last_columns(left)
    assert negative43.SMALL == SMALL and negative43.HIGH == Q(1, 4096)
    second43after.check(jobs)
    negative43.check(jobs)
    print("PASS full order-three comparison below 1/1024, both signs")
    if jobs:
        lowhigh.replay(top + bottom + finer, jobs)
        first43.replay(jobs)
        center43.reverse(True)
        center43.replay(list(center43.inputs()) + list(center43.inputs(EXTRA)), jobs)
        right43.replay(right43.reverse() + right43.forward()[0], jobs)
    else:
        first43.reverse(None)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    check(p.parse_args().jobs)
