#!/usr/bin/env python3
"""Replay the positive-sheet parameter box and all 28 all-marginal obstructions."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import gzip
import importlib.util
import json
import sys
from math import prod

HERE = Path(__file__).resolve().parent
GEOMETRY = HERE.parents[1] / "round14/obstructions/verify.py"
spec = importlib.util.spec_from_file_location("round14_clique_geometry", GEOMETRY)
geometry = importlib.util.module_from_spec(spec)
spec.loader.exec_module(geometry)
require = geometry.require

CENTER = tuple(map(Fraction, ("9/25", "11/50", "8/25", "1/32")))
RADIUS = Fraction(1, 3000)


def replay(proof, radius):
    require(proof["sign"] == 1 and type(proof["sign"]) is int, "wrong phase sheet")
    require(tuple(map(Fraction, proof["center"])) == CENTER, "wrong chart point")
    require(Fraction(proof["radius"]) == radius and radius > 0, "wrong box radius")
    bounds = [(t - radius, t + radius) for t in CENTER]
    corners = [geometry.corners_at(endpoint, 1) for endpoint in product(*bounds)]
    width = sum((b - a) ** 2 for a, b in bounds) / 8

    def plane_positive(form, remainder, slot):
        return all(
            geometry.positive_compression(form, planes[slot], remainder) for planes, _ in corners
        )

    cuts = []
    for word, h in proof["cuts"]:
        require(
            len(word) == 6 and all(type(x) is int and 0 <= x < 3 for x in word), "invalid cut word"
        )
        require(len(h) == 9 and all(type(x) is int for x in h), "invalid Hermitian cut")
        form, remainder = geometry.coefficients(h), geometry.error(h, width, True)
        for basis, outcome in enumerate(word):
            require(plane_positive(form, remainder, 3 * basis + outcome), f"failed cut {len(cuts)}")
        cuts.append(h)

    words = proof["words"]
    require(
        len(words) == len(set(words)) == 8 and all(type(v) is int and 0 <= v < 729 for v in words),
        "expected eight distinct words",
    )
    require(len(proof["mixtures"]) == 28, "expected 28 edge certificates")
    for (a, b), mixture in zip(combinations(words, 2), proof["mixtures"]):
        require(
            mixture
            and all(
                type(i) is int and 0 <= i < len(cuts) and type(n) is int and n > 0
                for i, n in mixture
            ),
            "invalid integer mixture",
        )
        h = [-sum(n * cuts[i][j] for i, n in mixture) for j in range(9)]
        form = geometry.coefficients(h)
        plane_error, line_error = geometry.error(h, width, True), geometry.error(h, width, False)
        left, right = [{3 * k + x for k, x in enumerate(geometry.WORDS[v])} for v in (a, b)]

        @lru_cache(None)
        def full_plane(slot):
            return plane_positive(form, plane_error, slot)

        for slot in left & right:
            require(full_plane(slot), f"failed common plane {slot} for {(a, b)}")
        for u, v in product(left - right, right - left):
            key = tuple(sorted((u, v)))
            require(
                all(geometry.trace_bounds(form, lines[key])[0] > line_error for _, lines in corners)
                or full_plane(u)
                or full_plane(v),
                f"failed mixed line {key} for {(a, b)}",
            )
    return words, len(cuts)


def newly_covered_fraction():
    folder = HERE.parents[1] / "round14/residual_witness"
    sys.path.insert(0, str(folder))
    archived_spec = importlib.util.spec_from_file_location(
        "round14_archived_residual", folder / "verify.py"
    )
    archived = importlib.util.module_from_spec(archived_spec)
    archived_spec.loader.exec_module(archived)
    require(archived.SECOND == CENTER and archived.SIGN == 1, "archived witness identity")
    archived.compare_prior_boxes(CENTER, RADIUS)
    archived.compare_partition(CENTER, RADIUS, contained_in_anchor=False)
    return (2 * RADIUS) ** 4 / (2 * prod(archived.WIDTH))


if __name__ == "__main__":
    with gzip.open(HERE / "certificate.json.gz", "rt") as source:
        words, count = replay(json.load(source), RADIUS)
    print(
        f"Verified {count} word cuts and all 28 pairs of {words} on the closed positive-sheet "
        f"box of radius {RADIUS}, for every shared marginal."
    )
    increment = newly_covered_fraction()
    summary = json.loads((HERE.parent / "coverage.json").read_text())
    baseline = json.loads((HERE.parents[1] / "round14/coverage.json").read_text())
    require(
        summary["baseline"] == "../round14/coverage.json"
        and summary["sign"] == 1
        and summary["closed_box"] == [[str(x - RADIUS), str(x + RADIUS)] for x in CENTER],
        "coverage receipt has a different box or baseline",
    )
    require(
        Fraction(summary["additional_excluded"]) == increment
        and Fraction(summary["all_states_excluded"])
        == Fraction(baseline["all_states_excluded"]) + increment
        and Fraction(summary["all_states_unresolved"])
        == Fraction(baseline["all_states_unresolved"]) - increment
        and Fraction(summary["all_states_excluded"]) + Fraction(summary["all_states_unresolved"])
        == 1,
        "coverage receipt disagrees with the disjoint box increment",
    )
    print(f"Newly covered fraction of the two signed chart sheets: {increment}.")
