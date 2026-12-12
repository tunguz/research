#!/usr/bin/env python3
"""Query an exact rational point of the round-fourteen chart, including closed faces."""
from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from fractions import Fraction as F
import gzip
from itertools import product
import json
from pathlib import Path

from coverage import WIDTHS, coords_path, require

HERE = Path(__file__).resolve().parent


def classify(sign, point):
    require(
        sign in (1, -1) and len(point) == 4 and all(0 <= x <= w for x, w in zip(point, WIDTHS)),
        "point outside the two-sheet chart",
    )
    with gzip.open(HERE / "residual.json.gz", "rt") as f:
        doc = json.load(f)
    depth = doc["depth"]
    require(
        doc["chart_widths"] == list(map(str, WIDTHS)) and doc["axis_cycle"] == [0, 1, 2, 3],
        "unexpected chart",
    )
    pieces = next(sheet["gap_length_pairs"] for sheet in doc["sheets"] if sheet["sign"] == sign)
    starts, ends = array("I"), array("I")
    last = 0
    it = iter(pieces)
    for gap, length in zip(it, it):
        start = last + gap
        last = start + length
        starts.append(start)
        ends.append(last)
    incident = []
    for i, (v, w) in enumerate(zip(point, WIDTHS)):
        units = 1 << ((depth + 3 - i) // 4)
        t = v * units / w
        a = t.numerator // t.denominator
        incident.append(
            [n for n in (a - 1, a) if (n == a or t.denominator == 1) and 0 <= n < units]
        )
    for coords in product(*incident):
        path = coords_path(depth, coords)
        i = bisect_right(starts, path) - 1
        if i < 0 or ends[i] <= path:
            return "All states excluded by a global word constraint."
    for name in doc["subtract_closed_boxes"]:
        for r in json.loads((HERE / name).read_text()):
            if sign == r["sign"] and all(
                F(a) <= v <= F(b) for v, (a, b) in zip(point, r["bounds"])
            ):
                return f"All states excluded by the local certificate ({r['method']})."
    return "Unresolved by the round-fourteen all-state partition."


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("sign", type=int, choices=(-1, 1))
    p.add_argument("half_angles", type=F, nargs=4)
    a = p.parse_args()
    print(classify(a.sign, a.half_angles))


if __name__ == "__main__":
    main()
