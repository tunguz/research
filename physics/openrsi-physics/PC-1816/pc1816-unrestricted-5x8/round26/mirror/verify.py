"""Integer replay for two reflected companion pairs, including unequal slopes."""
from concurrent.futures import ProcessPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("moment25", HERE.parents[1] / "round25/moment/verify.py")
moment = module_from_spec(spec)
spec.loader.exec_module(moment)
arcs = moment.arcs
require = arcs.require

# Slopes are recorded in hundredths. The angle coordinate is tan((pi-alpha)/4).
MEAN_PADDING = 1
ANGLE_DENOMINATOR = 20
PROJECTOR_DENOMINATOR = 1_000_000


def real_matrix(row, size):
    return arcs.hermitian([(x, 0) for x in row], size)


def difference(a, b):
    return [[moment.subtract(x, y) for x, y in zip(row, other)]
            for row, other in zip(a, b)]


def output_transpose(h):
    return [[h[3*(i//3)+j%3][3*(j//3)+i%3] for j in range(18)] for i in range(18)]


def check_slot(h, label, ratio):
    if label < 2:
        arcs.positive(arcs.restrict(h, arcs.anchor_columns(label)))
        return
    slot = (label-2)//2
    anchor, flipped = divmod(slot, 2)
    # The column matrix is bilinear in the unsigned angular coordinate and
    # the slope. Its conjugate covers the reversed angular orientation.
    cols = {}
    den = ANGLE_DENOMINATOR
    for i, t in enumerate((0, 1)):
        for j, r in enumerate(ratio):
            x, y = (r, -100) if label % 2 == 0 else (100, r)
            if flipped:
                y = -y
            cols[i, j] = arcs.lift_columns([
                {anchor: (100*den, 0)},
                {1-anchor: (den*x, -t*x), 2: (den*y, t*y)}])
    moment.latitude.check_controls(h, cols)


def verify_file(path):
    data = moment.load(path)
    bounds = data["bounds"]
    require(len(bounds) == 2 and all(moment.tilted.interval(x) for x in bounds),
            "two closed slope intervals")
    forms, total_bound = [], 0
    require(bool(data["words"]), "at least one word")
    for record in data["words"]:
        word = record["w"]
        require(all(type(label) is int and label in range(10) for label in word)
                and all(set(word).intersection(basis) for basis in moment.BASES),
                "the labels cover all four prescribed settings")
        h, j, k = (real_matrix(record[key], 18) for key in ("H", "J", "K"))
        forms.append(h)
        arcs.positive(j)
        arcs.positive(k)
        kernel_test = difference(difference(h, output_transpose(j)), moment.band.input_ppt_pullback(k))
        arcs.positive(arcs.restrict(kernel_test, arcs.kernel_columns()))
        corrections = record["old"]
        require(len(corrections) in (0, len(word)), "one optional correction per selected slot")
        word_bound = 0
        for index, label in enumerate(word):
            test = h
            if corrections:
                old = real_matrix(corrections[index], 18)
                arcs.positive(old)
                test = difference(h, output_transpose(old))
            check_slot(test, label, bounds[0 if label < 6 else 1])
            word_bound = max(word_bound, max(sum(abs(x) for x, _ in row) for row in test))
        total_bound += word_bound

    m = real_matrix(data["M"], 9)
    residual = arcs.averaged_difference(forms, m, include_swap=False)
    stable = [[(PROJECTOR_DENOMINATOR*x - (2*total_bound if i == j else 0), 0)
               for j, (x, _) in enumerate(row)] for i, row in enumerate(residual)]
    arcs.positive(stable)
    require(all(sum(m[3*i+j][3*i+j][0] for i in range(3)) < 0 for j in range(3)),
            "negative upper bound at each vertex of the averaged marginal simplex")
    return tuple(tuple(pair) for pair in bounds)


def covers(interval, cell):
    return (interval[0] <= max(0, cell - MEAN_PADDING)
            and min(100, cell + 1 + MEAN_PADDING) <= interval[1])


def main():
    paths = sorted((HERE / "certificates").glob("*.json.gz"))
    require(bool(paths), "missing integer certificates")
    with ProcessPoolExecutor(max_workers=min(4, len(paths))) as pool:
        rectangles = list(pool.map(verify_file, paths))
    ordered = rectangles + [(b, a) for a, b in rectangles]
    for i, j in combinations_with_replacement(range(100), 2):
        require(any(covers(a, i) and covers(b, j) for a, b in ordered),
                f"missing closed mean-slope cell at ({i},{j})")
    print(f"PASS {len(paths)} integer certificates cover all 10000 closed mean-slope cells "
          f"with independent within-plane slope differences <= {2*MEAN_PADDING}/100, "
          f"tan((pi-alpha)/4) <= 1/{ANGLE_DENOMINATOR} in both planes, "
          f"and matched projector radius 1/{PROJECTOR_DENOMINATOR}.", flush=True)


if __name__ == "__main__":
    main()
