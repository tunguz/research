"""Verify angle rectangles by a first-moment certificate on each closed cell."""
import gzip
import json
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("first_moment", HERE.parent / "first_moment/verify.py")
moment = module_from_spec(spec)
spec.loader.exec_module(moment)
forms = moment.arcs


def transpose_correction(h, k):
    # Transpose the output of k in input/output tensor order.
    return [[(h[i][j][0]-k[3*(i//3)+j%3][3*(j//3)+i%3][0],
              h[i][j][1]-k[3*(i//3)+j%3][3*(j//3)+i%3][1])
             for j in range(9)] for i in range(9)]


def check_slot(h, label, bounds, hand, depth=0):
    try:
        moment.check_slot(h, label, bounds, hand)
        return
    except ValueError:
        if label < 2 or depth >= 3:
            raise
    slot = (label-2)//2
    # A slot depends on just one slope and one angle. Test both closed halves.
    coordinate = (4 + slot//2) if depth % 2 == 0 else slot
    lo, hi = bounds[coordinate]
    mid = (lo+hi)//2
    forms.require(lo < mid < hi, "splittable support rectangle")
    for interval in ((lo, mid), (mid, hi)):
        part = list(bounds)
        part[coordinate] = interval
        check_slot(h, label, part, hand, depth+1)


def verify(path):
    with gzip.open(path, "rt") as stream:
        data = json.load(stream)
    hand, bounds = data["hand"], data["bounds"]
    forms.require(type(hand) is int and hand in (-1, 1), "relative orientation")
    forms.require(len(bounds) == 6 and all(len(row) == 2 and all(type(v) is int for v in row)
                  and 0 <= row[0] < row[1] <= moment.DEN for row in bounds), "six closed intervals")
    residual = [[forms.ZERO]*3 for _ in range(3)]
    for block in data["words"]:
        word = block["word"]
        forms.require(all(type(j) is int and 0 <= j < 10 for j in word)
                      and all(set(word).intersection(base) for base in moment.BASES), "partial word")
        h = forms.hermitian(block["H"], 9)
        moment.check_fifth(h, forms.hermitian(block["J"], 9))
        forms.require(len(word) == len(block["K"]), "old-slot corrections")
        for j, raw_k in zip(word, block["K"]):
            k = forms.hermitian(raw_k, 9)
            forms.positive(k)
            check_slot(transpose_correction(h, k), j, bounds, hand)
        for a in range(3):
            for b in range(3):
                x, y = moment.sum_entries(h[3*i+a][3*i+b] for i in range(3))
                residual[a][b] = forms.add(residual[a][b], (-x, -y))
    forms.positive(residual)
    return hand, bounds


def main():
    from itertools import product
    slope_box = ((780, 820), (1780, 1820), (980, 1020), (1480, 1520))
    checked = [verify(path) for path in sorted((HERE / "certificates").glob("*.json.gz"))]
    step = moment.DEN // 10
    ticks = list(range(0, moment.DEN + 1, step))
    cells = list(zip(ticks, ticks[1:]))
    for sign in (-1, 1):
        domains = [bounds for hand, bounds in checked if hand == sign]
        for a, b in product(cells, repeat=2):
            target = (*slope_box, a, b)
            forms.require(any(all(lo <= x and y <= hi for (lo, hi), (x, y) in zip(box, target))
                              for box in domains), f"uncovered closed angular cell {(a, b)}")
        print(f"PASS orientation {sign:+d}, {len(domains)} exact certificates, "
              "100/100 closed angular cells, four independent slope half-widths of 1/100.")


if __name__ == "__main__":
    main()
