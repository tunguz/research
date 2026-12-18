"""Check the fine flux cover on [1/256,1/128] and its lower complement.

All sets here index whole closed squares. Disjointness concerns indices,
so two neighbors can and should both contain the common face.
"""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import flux
import highq
import rowone
import rowtwo
import sharp

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled.")

HERE = Path(__file__).resolve().parent


def partition(target, parts):
    seen = set()
    for squares in parts:
        assert squares <= target and not seen & squares
        seen |= squares
    return target - seen


def totals(names):
    count = leaves = tests = states = depth = 0
    for name in names:
        for line in (HERE / (name + ".txt")).read_text().splitlines():
            roots, splits, _, _, _, _, hits, level, work = map(int, line.split()[-9:])
            count += 1
            leaves += roots + splits
            tests += hits
            states += work
            depth = max(depth, level)
    return count, leaves, tests, states, depth


def lower(base, tiny, lowmid):
    remaining = partition(
        base,
        [
            {(int(d[0]), int(d[2])) for _, _, d in tiny},
            set(lowmid),
        ],
    )
    recorded = set()
    for line in (HERE / "prelow.txt").read_text().splitlines():
        band, i, a, b = map(int, line.split())
        assert band == 0 and 0 <= i < 3 and 26 <= a < b <= 124
        run = flux.rectangle(i, i + 1, a, b)
        assert not recorded & run
        recorded.update(run)
    assert recorded == remaining
    # The alternative signs overlap near the zero of initial curvature.
    pos = {(i, j) for i, j in remaining if j <= (85, 84, 83)[i]}
    neg = {(i, j) for i, j in remaining if j >= (84, 82, 81)[i]}
    assert remaining == (flux.rectangle(0, 1, 28, 120) | flux.rectangle(1, 2, 28, 121))
    assert pos | neg == remaining
    assert (len(remaining), len(pos), len(neg)) == (185, 115, 75)
    # Analytic consequences for any failure. See the lower section of band.md.
    p = Q(27, 512)
    assert p * (Q(15, 16) - p) < Q(3, 64)
    assert p - 2 * Q(1, 64) * Q(63, 64) == Q(45, 2048) > Q(1, 46)

    def f(q):
        return 2 * q * (1 - q) * Q(11, 16) ** 2

    assert Q(21175, 131072) == f(Q(7, 32)) < f(Q(2, 3))
    assert Q(11, 48) - 2 * Q(1, 64) * Q(63, 64) > Q(19, 96)
    assert Q(32, 45) + Q(2, 9) * (1 - Q(1, 64) / Q(11, 16)) > Q(9, 10)
    assert Q(9, 10) * Q(8, 3) == Q(12, 5)
    assert Q(32, 33) + Q(2, 9) == Q(118, 99)
    assert f(Q(2, 3)) == Q(121, 576)
    assert Q(118, 99) * Q(576, 121) == Q(7552, 1331)
    assert Q(2, 3) - Q(7552, 1331) / 2200 > Q(85, 128)
    g = Q(1, 64)
    qmin = 2 * (1 - g) * (1 - g / Q(11, 16)) / (3 - 2 * g)
    assert Q(1, 2) < qmin == Q(2709, 4180) < Q(84, 128)
    assert qmin * Q(11, 16) > Q(57, 128)
    print(
        f"PASS before refinement 0<K<1/256, {len(remaining)} remaining squares, "
        f"at most {len(pos)} positive, {len(neg)} negative",
        flush=True,
    )

    # The maximum of q(1-q) on a grid cell occurs at an endpoint
    # because 1/2 is a grid line. w < 15/16 is strict.
    def possible(i, j):
        prod = max(Q(y * (128 - y), 128**2) for y in (j, j + 1))
        return 2 * Q(i + 1, 128) * prod * Q(15, 16) ** 2 > Q(1, 512)

    next_band = {(i, j) for i, j in remaining if possible(i, j)}
    assert next_band == flux.rectangle(0, 1, 28, 107) | flux.rectangle(1, 2, 28, 119)
    assert 128 * (Q(2, 3) - Q(12, 5) / 512) == Q(1271, 15) < 85
    next_pos = {(i, j) for i, j in next_band & pos if j < 85}
    next_neg = next_band & neg
    assert next_pos | next_neg == next_band
    assert (len(next_band), len(next_pos), len(next_neg)) == (170, 114, 60)
    print(
        "PASS before refinement 1/512<=K<1/256, 170 candidates, at most 114 positive, 60 negative"
    )

    return remaining, next_band


def check(jobs=None):
    covers, (base, target) = flux.audit()
    first = rowone.records()
    second = rowtwo.records()
    third = highq.records()
    stripes = {i: sharp.records(i) for i in (3, 4)}
    parents = [
        {(i, data[2] // sharp.SCALE) for _, _, data in stripes[i]} for i in (3, 4)
    ]
    pieces = [set(first), set(second), third, *parents]
    assert list(map(len, pieces)) == [40, 64, 32, 8, 10]
    assert not partition(target, pieces)
    counts = totals(("rowone", "rowtwo", "highq", "sharp3", "sharp"))
    assert counts == (514, 32784662, 9302207, 4681553065, 33)
    print(
        f"PASS all {len(target)} squares on [1/256,1/128], "
        f"{counts[0]} panels, {counts[1]} leaves, {counts[2]} strict tests, "
        f"{counts[3]} states, depth {counts[4]}",
        flush=True,
    )
    lowmid = rowtwo.records(bottom=True)
    candidates = lower(base, covers["tiny"], lowmid)
    if jobs is not None:
        flux.replay(covers, jobs)
        rowone.replay(first, jobs)
        rowtwo.replay(second, jobs)
        highq.replay(highq.inputs(), jobs)
        sharp.replay(stripes[3] + stripes[4], jobs)
        rowtwo.replay(lowmid, jobs, flux.BOTTOM)
    return candidates


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    check(p.parse_args().jobs)
