#!/usr/bin/env python3
"""Reconcile the local certificates against all 111 reconstructed scan records."""
from fractions import Fraction as F
from itertools import combinations
import gzip
import json

import verify_tubes as tubes
import verify_allstate_tubes as pairs
import verify_capacity_tubes as capacity


def read(name):
    return json.loads(gzip.decompress((tubes.HERE / (name + ".json.gz")).read_bytes()))


def main():
    rows = json.loads((tubes.HERE.parent / "points/inputs.json").read_text())
    cases = {r["label"]: r for r in rows}
    grids = {r["label"] for r in rows if r["category"] in ("grid_4d", "real_3d_grid")}
    pair_cases, weighted_cases, wide = map(read, ("allstate_tubes", "capacity_tubes", "grid_tubes"))
    labels = [r["label"] for r in pair_cases + weighted_cases]
    if len(cases) != 111 or len(labels) != 111 or set(labels) != set(cases):
        raise ValueError("the all-state cases must partition the 111 distinct inputs")
    if len(wide) != 52 or {r["label"] for r in wide} != grids:
        raise ValueError("the wider marginal tubes must cover all 52 regular-grid cases")
    if any(r["diagonal"] != cases[r["label"]]["diagonal_weights"] for r in wide):
        raise ValueError("unexpected reference marginal")
    for r in pair_cases + weighted_cases:
        if F(r.get("radius", r.get("parameter_radius", "0"))) < F(1, 50000):
            raise ValueError("all-state half-width too small")
    pairs.main()
    capacity.main()
    tubes.main()
    # Three negative controls, each checking the intended rejection path.
    entry = pair_cases[0]
    edge = next(combinations(entry["eight_words"], 2))
    centres, errors = pairs.case_geometry(
        cases[entry["label"]]["unitary"], F(entry["parameter_radius"])
    )
    bad = dict(forms=[[0] * 9], cut_words=[])
    try:
        pairs.pair_bundle(edge, bad, centres, errors)
    except ValueError as err:
        if "not strictly positive" not in str(err):
            raise
    else:
        raise RuntimeError("zero pair form passed")
    doc = weighted_cases[0]
    tamper = dict(doc, orbit_weights=[0] * len(doc["orbit_weights"]))
    try:
        capacity.verify(tamper, cases[doc["label"]])
    except ValueError as err:
        if "seven settings could cover" not in str(err):
            raise
    else:
        raise RuntimeError("zero total word weight passed")
    bad = dict(wide[0], state_radius="2")
    try:
        tubes.verify([bad])
    except ValueError as err:
        if "failed tube" not in str(err):
            raise
    else:
        raise RuntimeError("inflated state radius passed")
    print(
        "All 111 inputs covered at all states. All 52 wider tubes matched. Three tamper controls passed."
    )


if __name__ == "__main__":
    main()
