"""One coalescing companion pair with the other pair unrestricted."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import gzip
import json

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("angle25", HERE.parents[1] / "round25/angles/verify.py")
angle = module_from_spec(spec)
spec.loader.exec_module(angle)
moment, forms = angle.moment, angle.forms
BASES = ((0, 2, 3), (1, 6, 7), (1, 8, 9))
STABILITY = 1_000_000
EXTRA = 300  # Complex slope expansion in ten-thousandths.


def restriction(h, label, bounds, depth=0):
    if label < 2:
        forms.positive(forms.restrict(h, moment.columns(label, 0, 0, 1)))
        return
    slope_index = 1 if label in (6, 7) else 2
    slope, phase = bounds[slope_index], bounds[3]
    try:
        moment.check_rectangle(h, label, slope, phase, 1)
        return
    except ValueError:
        if depth >= 7:
            raise
    axis = 3 if phase[1] - phase[0] > slope[1] - slope[0] else slope_index
    lo, hi = bounds[axis]
    mid = (lo + hi) // 2
    forms.require(lo < mid < hi, "splittable slope or phase")
    for interval in ((lo, mid), (mid, hi)):
        child = list(bounds)
        child[axis] = interval
        restriction(h, label, child, depth + 1)


def complex_columns(label, real_part, imag_part):
    # Input copies of u and the appropriate companion perpendicular.
    unit = (10_000, 0)
    if label == 2:
        moving = {1: (real_part, -imag_part), 2: (-10_000, 0)}
    else:
        moving = {1: unit, 2: (real_part, imag_part)}
    return [{3 * i + k: value for k, value in col.items()}
            for i in range(3) for col in ({0: unit}, moving)]


def thick_restriction(h, label, slope, extra, depth=0):
    corners = {(i, j): complex_columns(label, slope[i], (-extra, extra)[j])
               for i, j in product(range(2), repeat=2)}
    controls = {}
    for (i, j), left in corners.items():
        for (k, l), right in corners.items():
            key = i + k, j + l
            term = forms.restrict(h, left, right)
            if key in controls:
                term = [[forms.add(x, y) for x, y in zip(row, old)]
                        for row, old in zip(term, controls[key])]
            controls[key] = term
    try:
        for matrix in controls.values():
            forms.positive(matrix)
    except ValueError:
        lo, hi = slope
        mid = (lo + hi) // 2
        if depth >= 7 or not lo < mid < hi:
            raise
        for child in ((lo, mid), (mid, hi)):
            thick_restriction(h, label, child, extra, depth + 1)


def check(data, extra=EXTRA):
    raw = data["bounds"]
    forms.require(len(raw) == 4 and all(len(row) == 2 and all(type(x) is int for x in row)
                  and 0 <= row[0] < row[1] <= 100 for row in raw), "four closed intervals")
    # Convert the second plane to the signed-phase verifier's denominator.
    forms.require(moment.DEN % 100 == 0, "compatible chart denominator")
    bounds = [[x * (moment.DEN // 100) for x in row] for row in raw]
    partial = [[forms.ZERO] * 3 for _ in range(3)]
    allowance = 0
    for block in data["words"]:
        word = block["w"]
        forms.require(len(word) == len(set(word)) == len(block["K"]) and
                      all(type(i) is int and any(i in base for base in BASES) for i in word)
                      and all(len(set(word).intersection(base)) == 1 for base in BASES),
                      "one selected outcome per nominal setting")
        h = forms.hermitian(block["H"], 9)
        moment.check_fifth(h, forms.hermitian(block["J"], 9))
        word_cost = 0
        for label, raw_k in zip(word, block["K"]):
            k = forms.hermitian(raw_k, 9)
            forms.positive(k)
            residual = angle.transpose_correction(h, k)
            if label in (2, 3):
                lo, hi = raw[0]
                thick_restriction(residual, label, (100 * lo - extra, 100 * hi + extra), extra)
            else:
                restriction(residual, label, bounds)
            row_norm = max(sum(abs(a) + abs(b) for a, b in row) for row in residual)
            word_cost = max(word_cost, row_norm)
        allowance += word_cost
        for a, b in product(range(3), repeat=2):
            x, y = moment.sum_entries(h[3 * i + a][3 * i + b] for i in range(3))
            partial[a][b] = forms.add(partial[a][b], (-x, -y))
    loaded = [[(STABILITY * x - (6 * allowance if i == j else 0), STABILITY * y)
               for j, (x, y) in enumerate(row)] for i, row in enumerate(partial)]
    forms.positive(loaded)
    return raw


def cover(boxes):
    """Prove containment of every closed cell, including the boundary of the cube."""
    charts = boxes + [[a, t, s, b] for a, s, t, b in boxes]
    cuts = [sorted({0, 100} | {x for box in charts for x in box[i]}) for i in range(4)]
    cells = 0
    for cell in product(*(zip(axis, axis[1:]) for axis in cuts)):
        forms.require(any(all(lo <= a and b <= hi for (lo, hi), (a, b) in zip(box, cell))
                          for box in charts), f"uncovered closed cell {cell}")
        cells += 1
    return cells


def main():
    paths = sorted((HERE / "certificates").glob("*.json.gz"))
    boxes = []
    words = 0
    for path in paths:
        with gzip.open(path, "rt") as source:
            data = json.load(source)
        boxes.append(check(data, extra=EXTRA))
        words += len(data["words"])
    cells = cover(boxes)
    print(f"PASS {len(boxes)} exact boxes, {words} word forms, {cells} closed cells")
    print(f"PASS independent first-plane complex slope expansion of {EXTRA}/10000")
    print("PASS additional matched projector perturbation on all four bases of 1/1000000")


if __name__ == "__main__":
    main()
