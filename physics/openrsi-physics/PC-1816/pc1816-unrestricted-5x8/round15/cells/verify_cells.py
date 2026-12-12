"""Verify a closed cover in all eight coordinates and a clique on each leaf."""

from collections import Counter
from fractions import Fraction
import gzip
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
# One unit is 1/300000, so I/3 is an exact grid point. Word multipliers use
# a separate denominator. All final sign tests are integer dot products.
GRID = 300000
WEIGHT = 10**8
CENTER = (GRID // 3, GRID // 3, 0, 0, 0, 0, 0, 0)
AXES = ("G00", "G11", "Re01", "Im01", "Re02", "Im02", "Re12", "Im12")


def module_at(name, path):
    spec = spec_from_file_location(name, path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def outer_box(bounds):
    box = []
    for name in AXES:
        lo, hi = [Fraction(bounds[name][s]["value"]) * GRID for s in ("lower", "upper")]
        box.append((lo.numerator // lo.denominator, -(-hi.numerator // hi.denominator)))
    return tuple(box)


def affine(h):
    return (h[2], h[0] - h[2], h[1] - h[2], *(2 * x for x in h[3:]))


def box_max(row, bounds):
    """GRID times the maximum of an affine form on a closed coordinate box."""
    return GRID * row[0] + sum(q * (hi if q > 0 else lo) for q, (lo, hi) in zip(row[1:], bounds))


def children(bounds, axis, threshold):
    lo, hi = bounds[axis]
    if not lo < threshold < hi:
        raise ValueError("split outside cell interior")
    return tuple(
        bounds[:axis] + (side,) + bounds[axis + 1 :] for side in ((lo, threshold), (threshold, hi))
    )


def main():
    marginal = module_at("round15_word_bounds", ROUND / "marginals/verify.py")
    pair = module_at("round15_pair_geometry", ROUND / "pairs/verify.py")
    cuts = marginal.check_cuts()
    root = outer_box(marginal.check_bounds(cuts)["coordinates"])
    word_rows = [affine(h) for h in cuts]
    bank = json.loads(gzip.decompress((ROUND / "pairs/bank.json.gz").read_bytes()))
    if (
        bank["sign"] != 1
        or tuple(map(Fraction, bank["half_angles"])) != marginal.POINT
        or pair.POINT != marginal.POINT
    ):
        raise ValueError("wrong pair geometry")
    pair_forms = {(a, b): h for a, b, h in bank["pairs"]}
    mesh, table, center = pair.geometry_data()
    data = json.loads(gzip.decompress((HERE / "certificate.json.gz").read_bytes()))
    cache = {}
    for a, b, weights in data["witnesses"]:
        if type(a) is not int or type(b) is not int or not 0 <= a < b < 729:
            raise ValueError("invalid words")
        if (a, b) not in cache:
            h = pair_forms[a, b]
            pair.verify_dual(table, center, mesh, a, b, pair.packed(h))
            cache[a, b] = affine(h)
    rows = []
    for a, b, weights in data["witnesses"]:
        row = [WEIGHT * v for v in cache[a, b]]
        for i, n in weights:
            if type(i) is not int or not 0 <= i < len(cuts) or type(n) is not int or n <= 0:
                raise ValueError("invalid single-word multiplier")
            row = [q + n * v for q, v in zip(row, word_rows[i])]
        rows.append(((a, b), row))

    sizes = Counter()
    used = set()

    def visit(node, region):
        if "split" in node:
            axis, t = node["split"]
            if type(axis) is not int or not 0 <= axis < len(AXES) or type(t) is not int:
                raise ValueError("invalid coordinate split")
            left, right = children(region, axis, t)
            visit(node["left"], left)
            visit(node["right"], right)
            return
        clique = node["words"]
        if not all(type(v) is int and 0 <= v < 729 for v in clique) or clique != sorted(
            set(clique)
        ):
            raise ValueError("invalid clique")
        if len(clique) < 20 or len(node["edges"]) != len(clique) * (len(clique) - 1) // 2:
            raise ValueError("missing clique edges")
        for e, index in zip(combinations(clique, 2), node["edges"]):
            if type(index) is not int or not 0 <= index < len(rows):
                raise ValueError("invalid edge certificate")
            edge, row = rows[index]
            if e != edge or box_max(row, region) >= 0:
                raise ValueError(f"non-strict or misidentified clique edge {e}")
            used.add(index)
        sizes[len(clique)] += 1

    visit(data["tree"], root)
    if (
        len(used) != len(rows)
        or min(sizes) != data["minimum"]
        or sum(sizes.values()) != data["leaves"]
    ):
        raise ValueError("incorrect proof summary")
    print(
        f"Verified {sum(sizes.values())} closed marginal cells, {len(cache)} distinct pair forms, "
        f"and a clique of at least {min(sizes)} at every viable marginal."
    )
    print("Certified clique sizes by cell count:", sorted(sizes.items()))


if __name__ == "__main__":
    main()
