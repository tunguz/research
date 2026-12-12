"""Exact first-moment word certificates on closed boxes of six chart coordinates."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import gzip
import json


HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("angle_arithmetic", HERE.parents[1] / "round23/arcs/verify.py")
arcs = module_from_spec(spec)
spec.loader.exec_module(arcs)
add, conj, require = arcs.add, arcs.conj, arcs.require
DEN = 2000
CENTER = (800, 1800, 1000, 1500, 1200, 1000)
BASES = ((0, 2, 3), (0, 4, 5), (1, 6, 7), (1, 8, 9))
ZERO = (0, 0)
ONE = (1, 0)


def sum_entries(values):
    re = im = 0
    for a, b in values:
        re += a
        im += b
    return re, im


def columns(label, slope, phase_parameter, hand):
    if label < 2:
        qubit = [{j: ONE} for j in range(3) if j != label]
    else:
        slot = (label - 2) // 2
        anchor = slot // 2
        signed_phase = (-1 if slot % 2 == 0 else 1) * (hand if anchor else 1) * phase_parameter
        h, w = (slope, -DEN) if label % 2 == 0 else (DEN, slope)
        qubit = [
            {anchor: (DEN**2, 0)},
            {1 - anchor: (DEN * h, -signed_phase * h), 2: (DEN * w, signed_phase * w)},
        ]
    return [{3 * i + k: z for k, z in col.items()} for i in range(3) for col in qubit]


def check_slot(h, label, bounds, hand):
    if label < 2:
        arcs.positive(arcs.restrict(h, columns(label, 0, 0, hand)))
        return
    slot = (label - 2) // 2
    rlo, rhi = bounds[slot]
    tlo, thi = bounds[4 + slot // 2]
    # A finer Bernstein grid can resolve controls whose whole-cell lower bound is loose.
    try:
        check_rectangle(h, label, (rlo, rhi), (tlo, thi), hand)
    except ValueError:
        rs = (rlo, (rlo + rhi) // 2, rhi)
        ts = (tlo, (tlo + thi) // 2, thi)
        for i, k in product(range(2), repeat=2):
            check_rectangle(h, label, rs[i:i + 2], ts[k:k + 2], hand)


def check_rectangle(h, label, slopes, phases, hand):
    corners = {(a, b): columns(label, slopes[a], phases[b], hand)
               for a, b in product(range(2), repeat=2)}
    coefficients = {}
    for (a, b), left in corners.items():
        for (c, d), right in corners.items():
            key = a + c, b + d
            term = arcs.restrict(h, left, right)
            if key in coefficients:
                term = [[add(x, y) for x, y in zip(row, previous)]
                        for row, previous in zip(term, coefficients[key])]
            coefficients[key] = term
    require(len(coefficients) == 9, "nine Bernstein coefficients")
    for matrix in coefficients.values():
        arcs.positive(matrix)


def fifth_kernel():
    # The four-index pairing uses row-major input/output coordinates |i,j>.
    # Remove the last diagonal entry to solve v00+v11+v22=0.
    return [{i: ONE, **({8: (-1, 0)} if i in (0, 4) else {})} for i in range(8)]


def check_fifth(h, j):
    arcs.positive(j)
    residual = []
    for a, b in product(range(3), repeat=2):
        row = []
        for c, d in product(range(3), repeat=2):
            x, y = h[3 * a + b][3 * c + d]
            s, t = j[3 * a + d][3 * c + b]
            row.append((x - s, y - t))
        residual.append(row)
    arcs.positive(arcs.restrict(residual, fifth_kernel()))


def verify(path):
    with gzip.open(path, "rt") as source:
        data = json.load(source)
    bounds, hand = data["bounds"], data["hand"]
    require(type(hand) is int and hand in (-1, 1), "relative chirality")
    require(len(bounds) == 6 and all(len(b) == 2 and all(type(x) is int for x in b)
                                     and 0 <= b[0] <= b[1] <= DEN for b in bounds), "six intervals")
    total = [[ZERO for _ in range(3)] for _ in range(3)]
    norm_sum = 0
    for block in data["words"]:
        word = block["word"]
        require(all(type(i) is int and 0 <= i < 10 for i in word)
                and all(set(word).intersection(base) for base in BASES), "four-setting word")
        h = arcs.hermitian(block["H"], 9)
        norm_sum += max(sum(abs(x) + abs(y) for x, y in row) for row in h)
        check_fifth(h, arcs.hermitian(block["J"], 9))
        for label in word:
            check_slot(h, label, bounds, hand)
        for i, k in product(range(3), repeat=2):
            x, y = sum_entries(h[3 * a + i][3 * a + k] for a in range(3))
            total[i][k] = add(total[i][k], (-x, -y))
    # The lifted marginal has trace three. Each of its words costs at most
    # 2 * radius * norm(H) per unit trace under matched projector changes.
    loading_den = 500000
    loaded = [[(loading_den * x - (6 * norm_sum if i == j else 0), loading_den * y)
               for j, (x, y) in enumerate(row)] for i, row in enumerate(total)]
    arcs.positive(loaded)
    print(f"PASS {path.name}, {len(data['words'])} first-moment forms")
    return hand, bounds


def covers(boxes, target):
    axes = []
    for i, (lo, hi) in enumerate(target):
        cuts = sorted({lo, hi} | {x for box in boxes for x in box[i] if lo < x < hi})
        axes.append(list(zip(cuts, cuts[1:])))
    count = 0
    for cell in product(*axes):
        require(any(all(a <= x and y <= b for (a, b), (x, y) in zip(box, cell))
                    for box in boxes), f"uncovered closed cell {cell}")
        count += 1
    return count


def main():
    paths = sorted((HERE / "certificates").glob("*.json.gz"))
    verified = [(p.name, *verify(p)) for p in paths]
    target = [(c - 120, c + 120) for c in CENTER]
    broad = [(400, 900), (1800, 2000), (600, 1000), (1000, 1500), (840, 1400), (840, 1040)]
    for hand in (-1, 1):
        boxes = [bounds for name, sign, bounds in verified
                 if sign == hand and name.startswith(("same_", "opposite_"))]
        cells = covers(boxes, target)
        print(f"PASS chirality {hand:+}, six independent half-widths of 3/50, "
              f"{len(boxes)} certificates cover {cells} closed cells")
        extended = [bounds for name, sign, bounds in verified if sign == hand and name.startswith("broad_")]
        covers(extended, broad)
        print(f"PASS chirality {hand:+}, asymmetric obtuse-azimuth box")


if __name__ == "__main__":
    main()
