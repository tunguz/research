#!/usr/bin/env python3
"""Exact union of the two signed CKM chart sheets and the local 6-by-7 exclusions."""
from argparse import ArgumentParser
from bisect import bisect_left
from functools import lru_cache
from fractions import Fraction as F
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
WIDTHS = (F(5, 12), F(1, 3), F(5, 12), F(1))
ROOT = tuple((F(0), F(1)) for _ in WIDTHS)
# Two disjoint copies of a dyadic Morton interval, one per phase sheet.
BITS = 36
SHEET = 1 << BITS
TOTAL = 2 * SHEET
OLD_DIGEST = "60ad7abb828981c0dc78b128e5791d4cfffcfa9c92a4341968b501532a1c133d"


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def axis_bits(depth, axis, coordinate):
    levels = (depth + 3 - axis) // 4
    require(0 <= coordinate < 1 << levels, "invalid CKM cell coordinate")
    return sum(
        ((coordinate >> (levels - 1 - k)) & 1) << (depth - 1 - axis - 4 * k) for k in range(levels)
    )


def coords_path(depth, coords):
    require(0 <= depth <= BITS and len(coords) == 4, "invalid CKM cell")
    return sum(axis_bits(depth, k, n) for k, n in enumerate(coords))


def linear_interval(sign, depth, path):
    require(
        sign in (1, -1) and 0 <= depth <= BITS and 0 <= path < 1 << depth,
        "invalid signed dyadic path",
    )
    length = 1 << (BITS - depth)
    start = (SHEET if sign < 0 else 0) + path * length
    return start, start + length


def merge(runs):
    result = []
    for a, b in sorted(runs):
        if result and a <= result[-1][1]:
            if b > result[-1][1]:
                result[-1] = result[-1][0], b
        else:
            result.append((a, b))
    return result


def read_cells(path, encoding):
    intervals = []
    for line in path.open():
        sign, depth, *position = map(int, line.split())
        if encoding == "auto":
            enc = "path" if len(position) == 1 else "coords"
        else:
            enc = encoding
        if enc == "path":
            require(len(position) == 1, "expected a binary path number")
            pos = position[0]
        else:
            pos = coords_path(depth, position)
        intervals.append(linear_interval(sign, depth, pos))
    covered = merge(intervals)
    require(
        sum(b - a for a, b in covered) == sum(b - a for a, b in intervals),
        f"overlapping leaves in {path.name}",
    )
    return covered


def mass(runs):
    return F(sum(b - a for a, b in runs), TOTAL)


def old_fingerprint(runs):
    # The reference digest is obtained from round13/boxes/verify_boxes.py,
    # including its stopping rules, in exactly this sheet and word-bit order.
    resolution = 1 << (BITS - 20)
    flag = bytearray(2 << 20)
    for a, b in runs:
        require(a % resolution == b % resolution == 0, "baseline depth exceeds 20")
        start, stop = a // resolution, b // resolution
        flag[start:stop] = bytes([1]) * (stop - start)
    require(
        sha256(flag).hexdigest() == OLD_DIGEST and sum(flag) == 1084377,
        "baseline differs from round thirteen",
    )


def intersection(a, b):
    overlap = tuple((max(x[0], y[0]), min(x[1], y[1])) for x, y in zip(a, b))
    return overlap if all(lo < hi for lo, hi in overlap) else None


def subtract(a, b):
    """Disjoint slabs of rectangle a outside rectangle b, ignoring boundaries of volume zero."""
    overlap = intersection(a, b)
    if overlap is None:
        return [a]
    parts = []
    core = list(a)
    for i, (lo, hi) in enumerate(overlap):
        x, y = core[i]
        for interval in ((x, lo), (hi, y)):
            if interval[0] < interval[1]:
                parts.append(tuple(core[:i] + [interval] + core[i + 1 :]))
        core[i] = lo, hi
    return parts


def volume(box):
    n = F(1)
    for lo, hi in box:
        n *= hi - lo
    return n


class Residual:
    def __init__(self, excluded):
        self.starts = [lo for lo, _ in excluded]
        self.ends = [hi for _, hi in excluded]

    def inside(self, rect, sign):
        # rect is normalized to a unit sheet. The total measure assigns half to each sheet.
        def visit(cell, depth, start, stop):
            hit = intersection(rect, cell)
            if hit is None:
                return F(0)
            i = bisect_left(self.starts, stop) - 1
            if i < 0 or self.ends[i] <= start:
                return volume(hit) / 2
            if self.starts[i] <= start and self.ends[i] >= stop:
                return F(0)
            require(depth < BITS, "unresolved terminal Morton interval")
            k = depth % 4
            lo, hi = cell[k]
            mid, split = (lo + hi) / 2, (start + stop) // 2
            left = cell[:k] + ((lo, mid),) + cell[k + 1 :]
            right = cell[:k] + ((mid, hi),) + cell[k + 1 :]
            return visit(left, depth + 1, start, split) + visit(right, depth + 1, split, stop)

        start = (sign < 0) * SHEET
        return visit(ROOT, 0, start, start + SHEET)


def self_test():
    # One half of the positive sheet excluded; a rectangle crossing it survives by 1/8.
    half = Residual([linear_interval(1, 1, 0)])
    cross = ((F(1, 4), F(3, 4)),) + ROOT[1:]
    require(
        half.inside(cross, 1) == F(1, 8) and half.inside(cross, -1) == F(1, 4),
        "partial cell or phase-sheet control",
    )
    require(
        sum(volume(b) for b in subtract(ROOT, cross)) == F(1, 2), "rectangle subtraction control"
    )
    for depth in (1, 5, 8):
        levels = [(depth + 3 - k) // 4 for k in range(4)]
        paths = set(coords_path(depth, c) for c in product(*(range(1 << k) for k in levels)))
        require(paths == set(range(1 << depth)), "Morton bijection control")


def export_residual(path, grid, region_files):
    # All global passes stop by depth 28. The fixed-depth runs are disjoint;
    # subtract the listed closed local boxes when using the export.
    step = 1 << (BITS - 28)
    sheets = []
    length = 0
    for sign, offset in ((1, 0), (-1, SHEET)):
        pairs = []
        cursor, previous_end = 0, 0
        for lo, hi in grid:
            a, b = max(0, lo - offset), min(SHEET, hi - offset)
            if a >= b:
                continue
            require(a % step == b % step == 0, "export depth too small")
            if cursor < a:
                pairs.extend(((cursor - previous_end) // step, (a - cursor) // step))
                previous_end = a
                length += a - cursor
            cursor = b
        if cursor < SHEET:
            pairs.extend(((cursor - previous_end) // step, (SHEET - cursor) // step))
            length += SHEET - cursor
        sheets.append({"sign": sign, "gap_length_pairs": pairs})
    require(F(length, TOTAL) == 1 - mass(grid), "residual export volume")
    package = {
        "depth": 28,
        "axis_cycle": [0, 1, 2, 3],
        "chart_widths": [str(w) for w in WIDTHS],
        "subtract_closed_boxes": [str(p.resolve().relative_to(HERE)) for p in region_files],
        "sheets": sheets,
    }
    with path.open("wb") as f, gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0) as out:
        out.write(json.dumps(package, separators=(",", ":")).encode())


def calculate(old, refined, words, extra, region_files, export=None):
    old_fingerprint(old)
    require(
        merge(old + refined) == refined, "a previously excluded cell is missing after refinement"
    )
    first = merge(refined + words)
    union = merge(first + extra)
    residual = Residual(union)
    previous = {1: [], -1: []}
    totals, region_counts = {}, {}
    for f in region_files:
        for r in json.loads(f.read_text()):
            sign, method = r["sign"], r["method"]
            require(
                type(sign) is int and sign in (1, -1) and len(r["bounds"]) == 4, "invalid region"
            )
            rect = tuple((F(a) / width, F(b) / width) for (a, b), width in zip(r["bounds"], WIDTHS))
            require(all(0 <= a < b <= 1 for a, b in rect), "region exceeds CKM chart")
            parts = [rect]
            for prior in previous[sign]:
                if intersection(rect, prior) is not None:
                    parts = [piece for p in parts for piece in subtract(p, prior)]
            totals[method] = totals.get(method, F(0)) + sum(residual.inside(p, sign) for p in parts)
            previous[sign].append(rect)
            region_counts[method] = region_counts.get(method, 0) + 1
    amounts = {
        "round13": mass(old),
        "additional_refined_triangles": mass(refined) - mass(old),
        "additional_word_constraints": mass(first) - mass(refined),
        "additional_targeted_word_constraints": mass(union) - mass(first),
        **{"additional_" + k: v for k, v in totals.items()},
    }
    closed = sum(amounts.values())
    if export:
        export_residual(export, union, region_files)
    return {
        "chart_measure": "uniform in the four CKM half angles, both sheets, normalized to one",
        "disjoint_contributions": {k: str(v) for k, v in amounts.items()},
        "local_box_counts": region_counts,
        "all_states_excluded": str(closed),
        "all_states_unresolved": str(1 - closed),
        "fraction_of_round13_residual_excluded": str((closed - mass(old)) / (1 - mass(old))),
        "base_word_method_alone": str(mass(words)),
        "triangle_method_alone": str(mass(refined)),
        "global_word_exclusions_including_refinement": str(mass(union)),
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("old", type=Path)
    parser.add_argument("refined", type=Path)
    parser.add_argument("words", type=Path)
    parser.add_argument("regions", nargs="*", type=Path)
    parser.add_argument("--additional-words", type=Path)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--export-residual", type=Path)
    args = parser.parse_args()
    self_test()
    extra = read_cells(args.additional_words, "auto") if args.additional_words else []
    report = calculate(
        read_cells(args.old, "path"),
        read_cells(args.refined, "path"),
        read_cells(args.words, "auto"),
        extra,
        args.regions,
        args.export_residual,
    )
    if args.receipt:
        require(report == json.loads(args.receipt.read_text()), "coverage receipt differs")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
