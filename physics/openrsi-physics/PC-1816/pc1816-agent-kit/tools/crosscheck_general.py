#!/usr/bin/env python3
"""Independent exact proof using clauses on directions and a recursive search over private words."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
from time import monotonic

from crosscheck_projective import ZERO, conj, expected_geometry, mul, orthogonal, perpendicular, ray_id, sub

ROOT = Path(__file__).resolve().parents[1]
population = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def norm(z):
    a, b = z
    return a*a - a*b + b*b


def quadratic(matrix, v):
    # Return v*H v. Exact cancellation of the nonreal component is another check.
    terms = [mul(mul(conj(v[i]), matrix[i][j]), v[j]) for i in range(3) for j in range(3)]
    real, other = (sum(parts) for parts in zip(*terms))
    check(other == 0, "Matrix is not Hermitian")
    return real


def adjugate(m):
    # Cyclic minor indices incorporate the sign of the (j,i) cofactor.
    return [[sub(mul(m[(j+1)%3][(i+1)%3], m[(j+2)%3][(i+2)%3]),
                 mul(m[(j+1)%3][(i+2)%3], m[(j+2)%3][(i+1)%3]))
            for j in range(3)] for i in range(3)]


def to_matrix(coeff):
    check(len(coeff) == 9 and all(type(x) is int for x in coeff), "Expected nine integer coefficients")
    out = [[ZERO for j in range(3)] for i in range(3)]
    for i in range(3):
        out[i][i] = (coeff[i], 0)
    for (i,j), x,y in zip(combinations(range(3),2), coeff[3::2], coeff[4::2]):
        out[i][j] = (x+y, 2*y)   # i sqrt(3) = 1 + 2 omega
        out[j][i] = conj(out[i][j])
    return out


def geometry():
    alice, original = expected_geometry()
    arays = sum(alice, [])
    special = {}
    for a,b in combinations(arays, 2):
        v = perpendicular(a,b)
        special[ray_id(v)] = v
    specials = list(special.values())
    check(len(arays) == 15 and len(specials) == 69, "Unexpected geometry")
    words = list(product(*alice))
    # A word is private when exactly one of the nine original bases excludes it.
    def excludes(setting, word):
        return all(any(orthogonal(a,v) for a in word) for v in setting)
    owners = [[j for j,b in enumerate(original) if excludes(b,w)] for w in words]
    check(all(owners), "The nine-setting construction admits a classical response")
    private = [w for w,o in zip(words,owners) if len(o)==1]
    counts = Counter(o[0] for o in owners if len(o)==1)
    check(len(private)==72 and sorted(counts.values())==[8]*9, "Wrong private-word set")
    # A plane atom denotes all rays perpendicular to a given Alice ray; a generic
    # such ray can kill just the words containing that Alice outcome.
    masks = [sum(1<<j for j,w in enumerate(private) if any(orthogonal(v,a) for a in w))
             for v in specials]
    masks.extend(sum(1<<j for j,w in enumerate(private) if a in w) for a in arays)
    return specials, arays, masks


def clauses(duals, isolated, planes):
    # A valid POVM needs a direction with negative expectation for EVERY
    # negative-trace H. Bad plane atoms are an upper bound on these directions.
    family = set()
    for coeff in duals:
        tr = sum(coeff[:3])
        check(tr < 0, "Separator must have strictly negative trace")
        h = to_matrix(coeff)
        adj = adjugate(h)
        clause = sum(1<<i for i,v in enumerate(isolated) if quadratic(h,v) < 0)
        for i,a in enumerate(planes, len(isolated)):
            # Trace and determinant on a^perp, both scaled by ||a||^2.
            compressed_trace = sum(map(norm, a))*tr - quadratic(h, a)
            compressed_det = quadratic(adj, a)
            if compressed_trace < 0 or compressed_det < 0:
                clause |= 1<<i
        check(clause != 0, "Every separator should see a negative atom somewhere")
        family.add(clause)
    minimal = []
    for clause in sorted(family, key=lambda m:(population(m), m)):
        if not any((m & clause)==m for m in minimal):
            minimal.append(clause)
    return minimal


def enumerate_core(masks, required, private_count, goal):
    @lru_cache(None)
    def possible(words):
        # Choosing an atom restricts the words this measurement can exclude.
        # Free atoms hit every word still under consideration, so granting all
        # of them is a safe relaxation. A viable atom retains at least goal.
        free = viable = 0
        restricted = []
        for g,mask in enumerate(masks):
            group = mask & words
            restricted.append(group)
            if group == words:
                free |= 1<<g
                viable |= 1<<g
            elif population(group) >= goal:
                viable |= 1<<g
        smallest = None
        best = len(masks)+1
        for c in required:
            if c & free:
                continue
            alternatives = c & viable
            n = population(alternatives)
            if n == 0:
                return False
            if n < best:
                smallest, best = alternatives, n
        if smallest is None:
            return True
        while smallest:
            bit = smallest & -smallest
            smallest ^= bit
            group = restricted[bit.bit_length()-1]
            if possible(group):
                return True
        return False
    survives = possible((1<<private_count)-1)
    return survives, possible.cache_info().currsize


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=ROOT/"dual/dual-list.json")
    args = parser.parse_args()
    t = monotonic()
    data = json.loads(args.certificate.read_text())
    isolated, planes, masks = geometry()
    constraints = clauses(data, isolated, planes)
    allowed, states = enumerate_core(masks, constraints, 72, 9)
    check(not allowed, "The listed separators leave a possible nine-private-word support")
    print(json.dumps({"private_words":72,"maximum_private_words_per_finite_POVM":8,
                      "separators":len(data),"minimal_clauses":len(constraints),
                      "cached_search_states":states,"special_ray_types":len(isolated),
                      "ordinary_plane_types":len(planes),"minimum_Bob_settings_fixed_model":9,
                      "elapsed_seconds":round(monotonic()-t,3)},indent=2))


if __name__=="__main__":
    main()
