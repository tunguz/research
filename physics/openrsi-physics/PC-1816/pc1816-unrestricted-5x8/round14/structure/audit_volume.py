#!/usr/bin/env python3
"""Independently union two triangle partitions, the word cells and certified local boxes."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

TOP = (F(5, 12), F(1, 3), F(5, 12), F(1))


def union_volume(rectangles, axis=0):
    """Sweep consecutive endpoint intervals, recurring over active rectangles."""
    if not rectangles:
        return F(0)
    ends = sorted({x for r in rectangles for x in r[axis]})
    volume = F(0)
    for a, b in zip(ends, ends[1:]):
        active = [r for r in rectangles if r[axis][0] <= a and b <= r[axis][1]]
        if active:
            volume += (b-a) * (1 if axis == 3 else union_volume(active, axis+1))
    return volume


def scatter(index, axis, level, depth):
    """Map an axis-index prefix to its positions in a full interleaved path."""
    return sum((index >> (level-1-j) & 1) << (depth-1-4*j-axis) for j in range(level))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("triangle20", type=Path)
    parser.add_argument("triangle26", type=Path)
    parser.add_argument("words26", type=Path)
    parser.add_argument("regions", type=Path, nargs="+", help="ordered JSON lists of local rectangles")
    parser.add_argument("--additional-words", type=Path, metavar="FILE",
                        help="also include this word partition, permitting depths up to 28")
    args = parser.parse_args()
    limit_depth = 28 if args.additional_words else 26
    levels = tuple((limit_depth+3-a)//4 for a in range(4))
    cells_per_sheet = 1 << limit_depth
    covered = {sign: bytearray(cells_per_sheet) for sign in (-1, 1)}
    def fraction():
        return F(sum(grid.count(1) for grid in covered.values()), 2*cells_per_sheet)

    for path, limit in ((args.triangle20, 20), (args.triangle26, 26)):
        with path.open() as stream:
            for line in stream:
                s, d, prefix = map(int, line.split())
                if s not in covered or not 0 <= d <= limit or not 0 <= prefix < 1 << d:
                    raise ValueError("invalid triangle cell")
                width = 1 << (limit_depth-d)
                start = width*prefix
                covered[s][start:start+width] = b"\x01"*width
        print(f"{path.name} cumulative {fraction()}", flush=True)

    table = {(a, l): [scatter(i, a, l, limit_depth) for i in range(1 << l)]
             for a, top in enumerate(levels) for l in range(top+1)}
    word_files = [(args.words26, 26)]
    if args.additional_words:
        word_files.append((args.additional_words, 28))
    for path, limit in word_files:
        with path.open() as stream:
            for line in stream:
                s, d, *p = map(int, line.split())
                if s not in covered or not 0 <= d <= limit or len(p) != 4 or min(p) < 0:
                    raise ValueError("invalid word cell")
                start = sum(table[a, (d+3-a)//4][i] for a, i in enumerate(p))
                width = 1 << (limit_depth-d)
                covered[s][start:start+width] = b"\x01"*width
        print(f"{path.name} cumulative {fraction()}", flush=True)
    base = fraction()
    store = defaultdict(list)
    size = tuple(1 << l for l in levels)
    for path in args.regions:
        records = json.loads(path.read_text())
        for r in records:
            s = r["sign"]
            rect = tuple((F(a)*n/t, F(b)*n/t) for (a, b), n, t in zip(r["bounds"], size, TOP))
            if s not in covered or len(r["bounds"]) != 4 or any(not 0 <= x < y <= n
                                                               for (x, y), n in zip(rect, size)):
                raise ValueError("invalid local cell")
            ranges = [range(int(x), -(-y.numerator//y.denominator)) for x, y in rect]
            for cell in product(*ranges):
                address = sum(table[a, levels[a]][i] for a, i in enumerate(cell))
                if covered[s][address]:
                    continue
                clipped = tuple((max(F(0), x-i), min(F(1), y-i)) for (x, y), i in zip(rect, cell))
                if all(x < y for x, y in clipped):
                    store[(s,)+cell].append(clipped)
        local = sum((union_volume(boxes) for boxes in store.values()), F(0))/(2*cells_per_sheet)
        print(f"{path.parent.name}/{path.name} ({len(records)} rectangles) cumulative {base+local}"
              f" residual {1-base-local}", flush=True)


if __name__ == "__main__":
    main()
