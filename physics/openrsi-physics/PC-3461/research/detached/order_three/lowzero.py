"""Order three, low-q part of the grid row touching g=0."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import flux
import rowtwo

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
UPPER = (".001953125", ".00390625")
INNER = (".0009765625", ".00390625")
BRIDGE = (INNER[0], UPPER[0])


def records():
    assert tuple(Q(float(x)) for x in flux.BOTTOM) == (0, Q(1, 256))
    assert tuple(Q(float(x)) for x in UPPER) == (Q(1, 512), Q(1, 256))
    assert tuple(Q(float(x)) for x in INNER) == (Q(1, 1024), Q(1, 256))
    parts = {flux.BOTTOM: {}, INNER: {}, UPPER: {}, BRIDGE: {}}
    for line in (HERE / "lowzero.txt").read_text().splitlines():
        column, scale, step, weight, qw, low, high, *data = line.split()
        interval = (low, high)
        j, m = int(column), int(scale)
        assert 28 <= j < 83 and m in (1, 2, 4, 8, 16)
        assert Q(0) < Q(float(step)) <= Q(0.315)
        assert 0 < Q(float(weight)) <= 8192 and 0 < Q(float(qw)) <= 8
        assert 2 * 128 * Q(1, 256 * m) == Q(1, m) <= 1
        v = list(map(int, data))
        a, b, c, d = v[:4]
        assert min(v) >= 0 and [a, b] == [0, m]
        assert j * m <= c < d <= (j + 1) * m
        roots, splits, bound, escape, node, cap, hit, level, work = v[4:]
        assert (
            roots == 56 * m * (d - c)
            and roots + splits == bound + escape + node + cap + hit
        )
        assert max(256 * m, 49 * 64) * 2**level < 2**53
        assert level <= 55 and work <= 200 * (roots + 2 * splits)
        parts[interval].setdefault((0, j), []).append(
            (Q(c, m), Q(d, m), step, weight, qw, m, data)
        )
    completed = set()
    for key in (flux.BOTTOM, INNER, UPPER):
        assert not completed & parts[key].keys()
        completed.update(parts[key])
    assert completed == flux.rectangle(0, 1, 28, 83)
    assert parts[BRIDGE].keys() <= parts[UPPER].keys()
    for interval, rows in parts.items():
        for (_, j), group in rows.items():
            edge = Q(j)
            for lo, hi, *_ in sorted(group):
                assert edge == lo < hi
                edge = hi
            assert edge == j + 1
        counts = [
            list(map(int, block[-1][-9:])) for group in rows.values() for block in group
        ]
        leaves = sum(d[0] + d[1] for d in counts)
        hits = sum(d[-3] for d in counts)
        work = sum(d[-1] for d in counts)
        depth = max((d[-2] for d in counts), default=0)
        print(
            f"PASS lowzero [{Q(interval[0])},{Q(interval[1])}], {len(rows)} squares, "
            f"{leaves} leaves, {hits} strict tests, {work} states, depth {depth}",
            flush=True,
        )
    return parts


def replay(parts, jobs):
    for interval, rows in parts.items():
        if rows:
            rowtwo.replay(rows, jobs, interval)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    args = p.parse_args()
    flux.constants()
    for name in ("outer", "sides", "strip"):
        flux.records(name)
    parts = records()
    if args.jobs:
        replay(parts, args.jobs)
