"""Exclude an entire near-coordinate strip by exact one-copy moment certificates."""
import gzip
import json
from itertools import product
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("round25_slots", HERE.parents[1] / "round25/angles/verify.py")
slots = module_from_spec(spec)
spec.loader.exec_module(slots)
moment, forms = slots.moment, slots.forms
SLOPE_DENOMINATOR = 1000


def check_anchor(h, anchor):
    columns = [{3*i+j: (1, 0)} for i in range(3) for j in range(3) if j != anchor]
    forms.positive(forms.restrict(h, columns))


def check_near_coordinate(h, label, cap):
    # Either selected perpendicular has columns u and e_base + z e_other,
    # with |z| <= 1/cap. The square contains the entire complex disk.
    base = 2 if label == 2 else 1
    def columns(x, y):
        return [col for i in range(3) for col in
                ({3*i: (cap, 0)}, {3*i+base: (cap, 0), 3*i+3-base: (x, y)})]
    for x, y in product((-1, 0), repeat=2):
        corners = {(i, j): columns(x+i, y+j) for i,j in product((0, 1), repeat=2)}
        pools = {}
        for (i,j), left in corners.items():
            for (k,l), right in corners.items():
                pools.setdefault((i+k, j+l), []).append(forms.restrict(h, left, right))
        for matrices in pools.values():
            forms.positive([[moment.sum_entries(m[a][b] for m in matrices)
                             for b in range(6)] for a in range(6)])


def verify(path):
    with gzip.open(path, "rt") as handle:
        data = json.load(handle)
    bounds = data["bounds"]
    forms.require(data["hand"] == 1 and len(bounds) == 6 and bounds[0] == bounds[4] == [0, 0],
                  "coordinate face in the rephased chart")
    forms.require(all(len(row) == 2 and all(type(x) is int for x in row)
                      and 0 <= row[0] <= row[1] <= moment.DEN for row in bounds),
                  "closed slope and azimuth intervals")
    total = [[forms.ZERO]*3 for _ in range(3)]
    for block in data["words"]:
        word = block["word"]
        forms.require(all(type(j) is int and 0 <= j < 10 for j in word)
                      and all(set(word).intersection(base) for base in moment.BASES),
                      "partial word hits every setting")
        form = forms.hermitian(block["H"], 9)
        moment.check_fifth(form, forms.hermitian(block["J"], 9))
        forms.require(len(block["K"]) == len(word), "old-slot certificates")
        for label, raw in zip(word, block["K"]):
            correction = forms.hermitian(raw, 9)
            forms.positive(correction)
            residual = slots.transpose_correction(form, correction)
            if label < 2:
                check_anchor(residual, label)
            elif label < 4:
                check_near_coordinate(residual, label, SLOPE_DENOMINATOR)
            elif label < 6:
                # This companion is real after rephasing. Subdivide only its slope.
                lo, hi = bounds[1]
                cuts = sorted({lo, hi} | {(lo*(8-j)+hi*j)//8 for j in range(1, 8)})
                for left, right in zip(cuts, cuts[1:] or cuts):
                    moment.check_rectangle(residual, label, (left, right), (0, 0), 1)
            else:
                slots.check_slot(residual, label, bounds, 1)
        for a in range(3):
            for b in range(3):
                x, y = moment.sum_entries(form[3*i+a][3*i+b] for i in range(3))
                total[a][b] = forms.add(total[a][b], (-x, -y))
    forms.positive(total)
    return [bounds[j] for j in (1, 2, 3, 5)]


def main():
    old_path = HERE.parents[1] / "round24/one_plane/verify.py"
    old_spec = spec_from_file_location("one_plane", old_path)
    old = module_from_spec(old_spec)
    old_spec.loader.exec_module(old)
    old.main()

    boxes = [verify(path) for path in sorted((HERE / "certificates").glob("*.json.gz"))]
    forms.require(moment.DEN == 2000 and 3 <= SLOPE_DENOMINATOR and 3*660 <= moment.DEN,
                  "slope scale and analytic cutoff")
    cells = assert_coverage(boxes)
    print(f"PASS one companion slope <= 1/{SLOPE_DENOMINATOR}, {len(boxes)} certificates, "
          f"{cells} closed cells outside the analytic regions, all other slopes and both azimuths free.")


def assert_coverage(boxes):
    # The older one-plane theorem covers a <= .33 or b <= c <= .33.
    # Test every remaining rectangular cell that meets b <= c.
    ticks = [sorted({0, 660, 2000} | {v for box in boxes for v in box[j]})
             for j in range(4)]
    axes = [list(zip(line, line[1:])) for line in ticks]
    cells = 0
    for a, b, c, t in product(*axes):
        if a[1] <= 660 or c[1] <= 660 or b[0] > c[1]:
            continue
        if b[0] == c[1]:
            b = c = (b[0], b[0])
        target = (a, b, c, t)
        forms.require(any(all(lo <= x and y <= hi for (lo, hi), (x, y) in zip(box, target))
                          for box in boxes), f"uncovered sorted parameter cell {target}")
        cells += 1
    return cells


if __name__ == "__main__":
    main()
