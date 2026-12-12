"""Enumerate all inclusion-minimal covers through eight Bob bases for the positive orbit."""

from collections import Counter
from itertools import permutations, product
import json
from pathlib import Path
from verify import finite, HERE

ALICE = (0, 30, 154, 384, 515)
bit_count = finite.popcount


def minimal_covers(words, budget):
    # If u is contained in v, hitting u guarantees hitting v.
    constraints = []
    for mask in sorted(set(words), key=lambda v: (bit_count(v), v)):
        if all(mask & u != u for u in constraints):
            constraints.append(mask)
    result = set()

    def visit(remaining, chosen, forbidden):
        if not remaining:
            if all(any(mask & chosen == bit for mask in constraints) for bit in bits(chosen)):
                result.add(tuple(bit.bit_length() - 1 for bit in bits(chosen)))
            return
        k = budget - bit_count(chosen)
        if k == 0:
            return
        available = sorted((mask & ~forbidden for mask in remaining), key=bit_count)
        used = count = 0
        for mask in available:
            if not mask & used:
                count += 1
                if not mask or count > k:
                    return
                used |= mask
        for bit in bits(available[0]):
            visit([mask for mask in remaining if not mask & bit], chosen | bit, forbidden)
            forbidden |= bit

    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit
            mask -= bit

    visit(constraints, 0, 0)
    return result


def stabilizer(g):
    phases = [s for s in range(1, 25) if g.mul[s][g.conj[s]] == 1]
    units = []
    for v in g.rays:
        norm = g.dot(v, v)
        k = next(k for k in range(1, 25) if g.mul[norm][g.mul[k][g.conj[k]]] == 1)
        units.append(tuple(g.mul[k][x] for x in v))
    target = {g.bases[k] for k in ALICE}
    special = set().union(*target)
    actions = set()
    for frame in target:
        for a, b, c in permutations(frame):
            for u, v in product(phases, repeat=2):
                cols = [
                    units[a],
                    tuple(g.mul[u][x] for x in units[b]),
                    tuple(g.mul[v][x] for x in units[c]),
                ]
                for anti in (False, True):

                    def move(i):
                        x = [g.conj[z] for z in g.rays[i]] if anti else g.rays[i]
                        y = [
                            g.add[g.add[g.mul[cols[0][j]][x[0]]][g.mul[cols[1][j]][x[1]]]][
                                g.mul[cols[2][j]][x[2]]
                            ]
                            for j in range(3)
                        ]
                        return g.ray_id[g.normalize(y)]

                    im = {i: move(i) for i in special}
                    if {tuple(sorted(im[i] for i in T)) for T in target} != target:
                        continue
                    rays = [move(i) for i in range(len(g.rays))]
                    actions.add(
                        tuple(g.basis_id[tuple(sorted(rays[i] for i in T))] for T in g.bases)
                    )
    return actions


def classes(g):
    census = json.loads((HERE / "results.json").read_text())
    winners = [
        row for block in census.values() for row in block["classes"] if row["status"] == "cover"
    ]
    finite.require([tuple(w["alice"]) for w in winners] == [ALICE], "different positive orbit")
    words = [x & y & z for x, y, z in finite.CoverSearch(g).partial([g.bases[i] for i in ALICE])]
    sets = minimal_covers(words, 8)
    actions = stabilizer(g)
    reps = []
    while sets:
        first = min(sets, key=lambda c: (len(c), c))
        orbit = {tuple(sorted(p[i] for i in first)) for p in actions}
        finite.require(first in orbit and orbit <= sets, "invalid stabilizer orbit")
        sets.difference_update(orbit)
        reps.append((first, len(orbit)))
    return reps


def receipt(g):
    representatives = classes(g)
    sizes = {}
    for n in (6, 7, 8):
        multiplicities = [size for bob, size in representatives if len(bob) == n]
        sizes[str(n)] = {"covers": sum(multiplicities), "classes": len(multiplicities)}
    # The basis order here matches the positivity and weakened-pattern proofs.
    bob = (5, 2, 59, 266, 188, 155)
    tuples = [g.bases[i] for i in ALICE]
    search = finite.CoverSearch(g)
    masks = [x & y & z for x, y, z in search.partial(tuples)]
    chosen = sum(1 << i for i in bob)
    finite.require(all(m & chosen for m in masks), "explicit six-basis cover fails")
    finite.require(
        representatives and min(len(c) for c, k in representatives) == 6, "different minimum"
    )
    return {
        "alice": list(ALICE),
        "bob": list(bob),
        "minimum": 6,
        "word_count": len(masks),
        "words_per_bob_basis": [sum(bool(m & (1 << i)) for m in masks) for i in bob],
        "private_words_per_bob_basis": [sum(m & chosen == 1 << i for m in masks) for i in bob],
        "minimal_covers_by_size": sizes,
    }


if __name__ == "__main__":
    found = receipt(finite.Geometry())
    finite.require(found == json.loads((HERE / "covers.json").read_text()), "cover receipt differs")
    print(
        "Finite Bob minimum",
        found["minimum"],
        "and inclusion-minimal covers",
        found["minimal_covers_by_size"],
    )
