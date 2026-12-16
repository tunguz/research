"""Replay just the 429 refinement panels in columns 98 and 99."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import audit43
import band
import lowhigh
import second43
import second43after

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

HERE = Path(__file__).resolve().parent
SMALL = Q(21175, 2**37)
HIGH = Q(1, 4096)


def parse(line):
    mode, j, m, n, h, w, q, lo, hi, *d = line.split()
    j, m, n = map(int, (j, m, n))
    assert mode in ("strong", "second", "after") and j in (98, 99)
    for t in (m, n):
        assert 2 <= t <= 2**16 and t & (t - 1) == 0
    assert Q(1, 2 * m) + Q(1, 2 * n) <= 1
    assert (
        0 < Q(float(h)) <= Q(0.37) and 0 < Q(float(w)) <= 4096 and 0 < Q(float(q)) <= 8
    )
    a, b, c, e, roots, splits, bound, escape, node, cap, hit, depth, states = map(
        int, d
    )
    assert 0 <= a < b <= m and j * n <= c < e <= (j + 1) * n
    assert roots == 56 * (b - a) * (e - c) and min(map(int, d)) >= 0
    assert roots + splits == bound + escape + node + cap + hit and states <= 200 * (
        roots + 2 * splits
    )
    assert depth <= (55 if mode == "strong" else 65)
    left, right = Q(float(lo)), Q(float(hi))
    assert 0 <= left < right <= HIGH
    # All possible g in this angular interval lie inside this panel.
    x, y = Q(c, 128 * n), Q(e, 128 * n)
    assert Q(1, 2) < x < y < 1
    ratio_min = 2 * y * (1 - y) * Q(11, 16) ** 2
    ratio_max = 2 * x * (1 - x) * Q(15, 16) ** 2
    assert Q(a, 128 * m) * ratio_max <= left and right <= Q(b, 128 * m) * ratio_min
    rect = (Q(c, n), Q(e, n), left, right)
    if mode == "strong":
        payload = (states, mode, 0, j, m, n, h, w, q, (lo, hi), d)
    else:
        args = [*d[:4], lo, hi, str(128 * m), str(128 * n), h, w, q]
        payload = (states, args, ["PASS", *d])
    return mode, rect, payload


def gaps(rectangles):
    # Each open q slice uses records containing its two closed faces.
    cuts = sorted({Q(98), Q(100)} | {x for r in rectangles for x in r[:2]})
    missing = []
    for a, b in zip(cuts, cuts[1:]):
        bound = SMALL
        for l, h in sorted((l, h) for c, e, l, h in rectangles if c <= a and b <= e):
            if l > bound:
                missing.append((a, b, bound, l))
            bound = max(bound, h)
        if bound < HIGH:
            missing.append((a, b, bound, HIGH))
    return missing


def check(jobs=None):
    rows = [parse(line) for line in (HERE / "negative43.txt").read_text().splitlines()]
    assert len(set(rect for _, rect, _ in rows)) == len(rows)
    for src in (lowhigh.source("strong"), second43.source(), second43after.source()):
        assert "assert(x.r >= 0x1p-45);" in src and 49 * 2**46 < 2**53
    runs = gaps([rect for _, rect, _ in rows])
    assert not runs, runs
    counts = {
        mode: sum(m == mode for m, _, _ in rows)
        for mode in ("strong", "second", "after")
    }
    assert counts == {"strong": 107, "second": 278, "after": 44}
    assert band.totals(("negative43",)) == (429, 16251099, 4774317, 2842628047, 46)
    audit43.check()
    print(
        "PASS negative-sign refinement,",
        len(rows),
        "panels,",
        sum(r[0] for _, _, r in rows),
        "states,",
        len(runs),
        "remaining ranges",
        flush=True,
    )
    if jobs:
        lowhigh.replay([r for m, _, r in rows if m == "strong"], jobs)
        second43.replay(
            second43.source(), [r for m, _, r in rows if m == "second"], jobs
        )
        second43.replay(
            second43after.source(), [r for m, _, r in rows if m == "after"], jobs
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--records-only", action="store_true")
    mode.add_argument("--jobs", type=int, choices=range(1, 33), metavar="N")
    check(parser.parse_args().jobs)
