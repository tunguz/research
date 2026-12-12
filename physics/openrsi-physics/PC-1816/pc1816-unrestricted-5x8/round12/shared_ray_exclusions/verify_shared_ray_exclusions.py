#!/usr/bin/env python3
"""Verify the plane obstruction on the pinned round-eleven Alice sharing census."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path


CENSUS = Path(__file__).with_name("aa_sharing_census_r11.json")
CENSUS_HASH = "8051cc348df6e89f252e7b01b65d109d3b0f0bb374d541547c4a26955bbff095"

# Regression expectations only. The witness search never reads these lists.
EXPECTED = {
    "5x8": {
        "previous": [10, 16, 18], "transversal": [9, 14, 17], "plane": [15],
        "shared_types": 19, "shared_skeletons": 8424193,
        "previous_skeletons": 47875, "additional_skeletons": 999890,
    },
    "6x7": {
        "previous": [26, 44, 46], "transversal": [23, 25, 38, 40, 45],
        "plane": [42, 43], "shared_types": 49, "shared_skeletons": 87754296,
        "previous_skeletons": 25978, "additional_skeletons": 1803252,
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reconstruct_bases(m, row):
    """Recover ray IDs independently from the lists of bases sharing each ray."""
    bases = [[] for _ in range(m)]
    for ray, incident in enumerate(row["fam"]):
        require(len(incident) >= 2 and len(set(incident)) == len(incident), "bad incidence")
        for i in incident:
            require(0 <= i < m, "basis index out of range")
            bases[i].append(ray)
    next_ray = len(row["fam"])
    for basis in bases:
        require(len(basis) <= 3, "more than three shared rays in a basis")
        while len(basis) < 3:
            basis.append(next_ray)
            next_ray += 1
    require(bases == row["tris"], "incidence lists disagree with basis triples")
    require(row["R_A"] == next_ray and row["k_AA"] == 3*m - next_ray, "ray count mismatch")
    bases = list(map(frozenset, bases))
    require(all(len(a & b) <= 1 for a, b in combinations(bases, 2)), "nonlinear basis family")
    return bases


def find_witness(bases):
    rays = sorted(set().union(*bases))
    for pair in combinations(rays, 2):
        if all(set(pair) & basis for basis in bases):
            return "transversal", pair

    # For an anchor s, use two different bases through s. Their remaining
    # rays form different orthonormal pairs in the same complex plane.
    for s in rays:
        incident = [basis - {s} for basis in bases if s in basis]
        missing = [basis for basis in bases if s not in basis]
        for first, second in combinations(incident, 2):
            for r, t in product(sorted(first), sorted(second)):
                if all({r, t} & basis for basis in missing):
                    return "plane", (s, r, t)
    return None, ()


def valid_witness(bases, kind, rays):
    """Check proof premises directly, including the orthogonal-partner condition."""
    if not set(rays) <= set().union(*bases):
        return False
    if kind == "transversal":
        return len(set(rays)) == len(rays) == 2 and all(any(r in b for r in rays) for b in bases)
    if kind != "plane" or len(set(rays)) != 3 or len(rays) != 3:
        return False
    s, r, t = rays
    # In s-perp the third ray of {s,r,u} is the unique ray orthogonal to r.
    # t must lie in s-perp and be distinct from this third ray.
    r_bases = [b for b in bases if {s, r} <= b and t not in b]
    t_in_plane = any({s, t} <= b for b in bases)
    return bool(r_bases) and t_in_plane and all(s in b or r in b or t in b for b in bases)


def verify_shape(name, shape):
    m, n = (int(x) for x in name.split("x"))
    require((shape["m"], shape["n"]) == (m, n), "wrong shape")
    expected = EXPECTED[name]
    require(len(shape["hypergraphs"]) == expected["shared_types"] + 1, "wrong census length")
    found = {kind: [] for kind in ("previous", "transversal", "plane")}
    previous_count = additional_count = shared_count = shared_types = 0
    witness_rows = []

    for index, row in enumerate(shape["hypergraphs"]):
        require(row["ha_idx"] == index, "misindexed census row")
        bases = reconstruct_bases(m, row)
        degrees = Counter(ray for basis in bases for ray in basis)
        maximum = max(degrees.values())
        previous = maximum >= m-1
        require(maximum == row["max_ray_deg"], "wrong maximum incidence")
        require(previous is row["killed_by_Thm_R11_B1"], "wrong prior exclusion")
        count = row["total"]
        require(count > 0 and count == sum(row["by_d"].values()), "invalid skeleton subtotal")

        kind, witness = find_witness(bases)
        if row["k_AA"] == 0:
            require(kind is None, "disjoint control unexpectedly excluded")
            continue
        shared_count += count
        shared_types += 1
        if previous:
            require(kind == "transversal" and valid_witness(bases, kind, witness),
                    "missing transversal proof for a prior exclusion")
            found["previous"].append(index)
            previous_count += count
        elif kind:
            require(valid_witness(bases, kind, witness), "invalid new witness")
            found[kind].append(index)
            additional_count += count
            witness_rows.append({"id": index, "rule": kind, "rays": witness, "skeletons": count})

    for kind, indices in found.items():
        require(indices == expected[kind], f"{name} {kind} exclusion IDs differ")
    require(shared_types == expected["shared_types"] == shape["n_HA_kge1"], "shared-type count")
    require(shared_count == expected["shared_skeletons"] == shape["total_kge1"], "shared subtotal")
    require(previous_count == expected["previous_skeletons"] == shape["killed_Thm_R11_B1_skeletons"],
            "prior exclusion subtotal")
    require(additional_count == expected["additional_skeletons"], "additional exclusion subtotal")
    return {
        "previous_ids": found["previous"], "new_witnesses": witness_rows,
        "new_skeletons": additional_count,
        "remaining_types": shared_types - len(found["previous"]) - len(witness_rows),
    }


def run_controls(shapes):
    # Three further exclusions require the plane argument even after arbitrary
    # ray/basis relabelling. An orthogonal pair or an uncovered basis must fail.
    row = shapes["5x8"]["hypergraphs"][15]
    bases = reconstruct_bases(5, row)
    require(valid_witness(bases, "plane", (1, 0, 2)), "missing #15 plane witness")
    require(not valid_witness(bases, "plane", (1, 0, 3)), "accepted orthogonal alternatives")
    require(not valid_witness(bases, "plane", (1, 0, 4)), "accepted ray outside certified plane")
    require(not valid_witness(bases, "transversal", (0, 2)), "accepted incomplete transversal")
    disjoint = bases + [frozenset((200, 201, 202))]
    require(find_witness(disjoint)[0] is None, "ignored an uncovered basis")
    relabelled = [frozenset(500 - ray for ray in basis) for basis in reversed(bases)]
    kind, witness = find_witness(relabelled)
    require(kind == "plane" and valid_witness(relabelled, kind, witness), "relabelling changed rule")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, default=CENSUS, help="pinned R11 census JSON")
    args = parser.parse_args()
    raw = args.census.read_bytes()
    require(sha256(raw).hexdigest() == CENSUS_HASH, "round-eleven census SHA-256 mismatch")
    census = json.loads(raw)
    require(census["schema"] == "pc1816_r11_aa_sharing_census_v1", "unexpected census schema")
    shapes = census["shapes"]
    require(set(shapes) == set(EXPECTED), "unexpected census shapes")
    results = {name: verify_shape(name, shapes[name]) for name in EXPECTED}
    run_controls(shapes)
    totals = {
        "previous_types": sum(len(result["previous_ids"]) for result in results.values()),
        "additional_types": sum(len(result["new_witnesses"]) for result in results.values()),
        "additional_skeletons": sum(result["new_skeletons"] for result in results.values()),
        "remaining_shared_types": sum(result["remaining_types"] for result in results.values()),
    }
    require(totals == {"previous_types": 6, "additional_types": 11,
                       "additional_skeletons": 2803142, "remaining_shared_types": 51},
            "incorrect combined totals")
    print(json.dumps({"census_sha256": CENSUS_HASH, "shapes": results, **totals}, indent=2))


if __name__ == "__main__":
    main()
