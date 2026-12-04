"""Replay the three-anchored-outsider KS bound using only the Python standard library."""
import json
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED_HOSTS = [
    ((1, -4, -2), (2, -1, 3), (5, -2, -4)),
    ((1, -4, -2), (2, -1, 3), (5, 4, -2)),
]

def require(condition, message):
    if not condition:
        raise ValueError(message)

def ray(vector):
    divisor = gcd(*vector)
    require(divisor > 0, "The zero vector does not represent a ray")
    if next(entry for entry in vector if entry) < 0:
        divisor = -divisor
    return tuple(entry // divisor for entry in vector)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def cross(a, b):
    return ray((a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0]))

def frames():
    # The simultaneous sign reversal acts trivially on projective rays.
    for perm in permutations(range(3)):
        for signs in product((1, -1), repeat=2):
            yield perm, (1, *signs)

def transform(vector, frame):
    perm, signs = frame
    return ray(tuple(vector[i]*sign for i, sign in zip(perm, signs)))

def base_rays():
    return sorted({ray(v) for v in product(range(-2, 3), repeat=3) if any(v)})

def anchored_hosts():
    base = set(base_rays())
    outside = {cross(a, b) for a, b in combinations(base, 2)} - base
    exterior_neighbors = {u: {v for v in outside if dot(u, v) == 0} for u in outside}
    interior_neighbors = {u: {v for v in base if dot(u, v) == 0} for u in outside}
    inner_triad = {u: any(dot(a, b) == 0 for a, b in combinations(ns, 2))
                   for u, ns in interior_neighbors.items()}
    require((len(base), len(outside)) == (49, 300), "Unexpected ray alphabet")
    # An outsider without an exterior neighbor could pass both criticality
    # conditions only if it had an inner triad and >=3 internal neighbors.
    require(not any(inner_triad[u] and len(interior_neighbors[u]) >= 3 for u in outside),
            "Wedge reduction would miss a possible isolated exterior ray")
    # Every graph on three vertices without isolates contains a spanning wedge.
    wedges = {tuple(sorted((u, v, w))) for u, ns in exterior_neighbors.items()
              for v, w in combinations(ns, 2)}

    def eligible(u, triple):
        neighbors = interior_neighbors[u] | (set(triple) & exterior_neighbors[u])
        return len(neighbors) >= 3 and any(dot(a, b) == 0 for a, b in combinations(neighbors, 2))

    def canonical(triple):
        return min(tuple(sorted(transform(v, frame) for v in triple)) for frame in frames())

    triples = {t for t in wedges if all(eligible(u, t) for u in t)}
    hosts = sorted({canonical(t) for t in triples})
    require((len(wedges), len(triples)) == (1332, 48), "Unexpected number of exterior triples")
    require(hosts == EXPECTED_HOSTS, "Unexpected orbit representatives")
    print(f"Geometry: {len(base)} alphabet rays, {len(outside)} exterior candidates, "
          f"{len(wedges)} wedges, {len(triples)} eligible triples, {len(hosts)} orbits.")
    return hosts

def clauses(host):
    edges = {p for p in combinations(range(len(host)), 2) if dot(host[p[0]], host[p[1]]) == 0}
    triads = [t for t in combinations(range(len(host)), 3) if all(p in edges for p in combinations(t, 2))]
    return edges, triads

def can_hit_within(cuts, budget):
    # Hitting a cut also hits its supersets. Process smaller cuts first.
    ordered = sorted(set(cuts), key=lambda cut: (len(cut), tuple(sorted(cut))))
    minimal = []
    for cut in ordered:
        if not any(smaller <= cut for smaller in minimal):
            minimal.append(cut)
    masks = tuple(sum(1 << v for v in cut) for cut in minimal)

    @lru_cache(None)
    def search(family, remaining):
        if remaining < 0:
            return False
        if not family:
            return True
        # Each disjoint cut consumes a distinct selected alphabet ray.
        used = 0
        lower_bound = 0
        for mask in family:
            if not (mask & used):
                used |= mask
                lower_bound += 1
                if lower_bound > remaining:
                    return False
        # In every solution at least one selected ray hits the first cut.
        choices = family[0]
        while choices:
            bit = choices & -choices
            choices ^= bit
            residual = tuple(mask for mask in family if not mask & bit)
            if search(residual, remaining - 1):
                return True
        return False

    possible = search(masks, budget)
    return possible, search.cache_info().currsize

def verify(host, cert):
    require([tuple(v) for v in cert["host"]] == host, "Certificate is for another host")
    require(cert["limit"] == 30 and cert["forced"] == [49, 50, 51], "Invalid target")
    edges, triads = clauses(host)
    cuts = []
    for index, (excluded, color_one) in enumerate(cert["cuts"]):
        require(all(type(i) is int for i in excluded + color_one), f"Invalid ray index in cut {index}")
        cut = frozenset(excluded)
        ones = frozenset(color_one)
        require(cut <= set(range(49)), f"Cut {index} removes a ray outside the alphabet")
        require(ones <= set(range(52)) - cut, f"Cut {index} colors an absent ray")
        require(all(not (set(edge) <= ones) for edge in edges), f"Invalid pair coloring on cut {index}")
        require(all(len(set(t) & ones) == 1 for t in triads if not (set(t) & cut)),
                f"Invalid triad coloring on cut {index}")
        cuts.append(cut)
    possible, visited = can_hit_within(cuts, budget=27)
    require(not possible, "A hitting set of size at most 27 survives")
    print(f"Verified host with exterior rays {host[-3:]}, {len(cuts)} colorings, {visited} hitting subproblems.")

def main():
    for index, exterior in enumerate(anchored_hosts(), 1):
        cert = json.loads((HERE / f"host-{index}.json").read_text())
        verify(base_rays() + list(exterior), cert)
    print("Verified both hosts. No vertex-critical set of at most 30 rays has exactly three anchored outsiders.")

if __name__ == "__main__":
    main()
