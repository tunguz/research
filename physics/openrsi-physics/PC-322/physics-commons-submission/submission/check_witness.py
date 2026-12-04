"""Replay the 33-ray companion construction. Requires Python 3.9+."""

import json
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def ray(vector):
    if len(vector) != 3 or any(type(x) is not int for x in vector) or not any(vector):
        raise ValueError("Expected three integer coordinates representing a nonzero ray")
    divisor = gcd(*vector)
    if next(x for x in vector if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in vector)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def squared_overlap(a, b):
    return Fraction(dot(a, b) ** 2, dot(a, a) * dot(b, b))


def has_coloring(clauses):
    """Branch on a ray's color, respecting any color forced by a unit clause."""
    if not clauses:
        return True
    shortest = min(clauses, key=len)
    if not shortest:
        return False
    first = shortest[0]
    for literal in ((first,) if len(shortest) == 1 else (first, -first)):
        residual = [tuple(x for x in clause if x != -literal)
                    for clause in clauses if literal not in clause]
        if has_coloring(residual):
            return True
    return False


def main():
    points = [ray(v) for v in json.loads((HERE / "rays.json").read_text())["rays"]]
    host_data = json.loads((HERE / "certificates" / "case2-host-01.json").read_text())
    host = [ray(v) for v in host_data["host"]]
    alphabet = {ray(v) for v in product(range(-2, 3), repeat=3) if any(v)}
    if len(points) != 33 or len(set(points)) != 33:
        raise ValueError("Expected 33 distinct projective directions")
    if (set(host[:49]) != alphabet or len(host) != 52 or
            set(points) - alphabet != set(host[49:]) or len(set(points) & alphabet) != 30):
        raise ValueError("Expected 30 alphabet rays and the three exterior rays from mixed host 01")

    indices = range(1, len(points) + 1)
    edges = {(i, j) for i, j in combinations(indices, 2) if dot(points[i-1], points[j-1]) == 0}
    triples = [t for t in combinations(indices, 3) if all(e in edges for e in combinations(t, 2))]
    if (len(edges), len(triples)) != (76, 18):
        raise ValueError("Unexpected pair or triple count")
    # Every pair forbids two ones. Each complete triple also requires at least one one.
    clauses = [(-i, -j) for i, j in sorted(edges)] + triples
    if has_coloring(clauses):
        raise ValueError("The proposed construction is colorable")
    for i in indices:
        deletion = [c for c in clauses if i not in c and -i not in c]
        if not has_coloring(deletion):
            raise ValueError(f"Deleting ray {i} leaves an uncolorable subset")

    # Each disjoint pair must contribute an outsider in every frame. Orthogonal
    # maps preserve squared normalized overlaps, which are well-defined on rays.
    pairs = [((0, 0, 1), (2, -3, -1)),
             ((0, 1, -2), (0, 1, -3)),
             ((0, 1, -1), (5, 3, 1))]
    ends = {p for pair in pairs for p in pair}
    overlaps = [squared_overlap(a, b) for a, b in pairs]
    spectrum = {squared_overlap(a, b) for a, b in combinations(alphabet, 2)}
    if len(ends) != 6 or not ends <= set(points) or not spectrum.isdisjoint(overlaps):
        raise ValueError("The disjoint pairs do not certify three outsiders in every frame")

    print("Mixed host 01: 30 alphabet rays and 3 outsiders, 33 distinct rays in total.")
    print(f"{len(edges)} orthogonal pairs and {len(triples)} mutually orthogonal triples.")
    print("Uncolorable. Deleting any of the 33 rays restores colorability.")
    print("Squared overlaps absent from the alphabet:", ", ".join(map(str, overlaps)))
    print("Minimum number of outsiders across all orthogonal frames: 3.")


if __name__ == "__main__":
    main()
