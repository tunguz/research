#!/usr/bin/env python3
"""Check exact necessary conditions for the saved Schmidt-metric adjacency graphs.

Assume three pairwise K-orthogonal rays in each Alice setting, globally
distinct ray directions, and K Hermitian positive definite. An input edge
means ordinary Hermitian orthogonality. A contradiction rules out the graph.
A run without a contradiction leaves its realizability undecided.

Example, from the directory containing this file:
    python3 check_metric_power_cores.py 4 ../nonmax/results/cegar_P4B11_state.json
"""
import argparse
from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path


def find_obstruction(settings, edges, power_limit, distinct_rays=True):
    vertices = list(product(range(settings), range(3)))
    # orthogonal[a,b] contains m if a* K^m b = 0.
    # parallel[a,b] contains k if a is proportional to K^k b.
    orthogonal = defaultdict(set)
    parallel = defaultdict(set)

    def add_orthogonal(a, b, m):
        if abs(m) <= power_limit:
            orthogonal[a, b].add(m)
            orthogonal[b, a].add(m)

    def add_parallel(a, b, k):
        if abs(k) <= power_limit:
            parallel[a, b].add(k)
            parallel[b, a].add(-k)

    def fact_count():
        return sum(map(len, orthogonal.values())) + sum(map(len, parallel.values()))

    for a in vertices:
        add_parallel(a, a, 0)
    for a, b in combinations(vertices, 2):
        if a[0] == b[0]:
            add_orthogonal(a, b, 1)
    for u, v in edges:
        a, b = tuple(u), tuple(v)
        if a not in vertices or b not in vertices or a == b:
            raise ValueError(f"Invalid input edge {u}, {v}")
        add_orthogonal(a, b, 0)

    while True:
        previous = fact_count()
        for a, b in product(vertices, repeat=2):
            powers = orthogonal[a, b]
            shifts = parallel[a, b]
            if powers and shifts:
                m, k = min(powers), min(shifts)
                # This would make b* K^(m+k) b zero. Every power of K is positive.
                return {"rule": "positivity", "a": a, "b": b, "m": m, "k": k}
            if distinct_rays and a != b and 0 in shifts:
                return {"rule": "distinct_rays", "a": a, "b": b}

        for a, b in product(vertices, repeat=2):
            for k in sorted(parallel[a, b]):
                if a == b and k == 0:
                    continue
                for c in vertices:
                    for q in sorted(orthogonal[b, c]):
                        add_orthogonal(a, c, q - k)
                    for shift in sorted(parallel[b, c]):
                        add_parallel(a, c, k + shift)

        for b, c in combinations(vertices, 2):
            by_difference = defaultdict(list)
            for a in vertices:
                for m, n in product(sorted(orthogonal[a, b]), sorted(orthogonal[a, c])):
                    # If b* K^r c=0 for any r, b cannot be proportional to
                    # K^j c for any j, since c* K^(r+j) c is positive.
                    if (distinct_rays and m == n) or orthogonal[b, c]:
                        by_difference[n - m].append((a, m))
            for hits in by_difference.values():
                for (a, m), (d, p) in combinations(hits, 2):
                    # K^m a and K^p d are both perpendicular to b and K^(n-m)c.
                    # Those two rays are independent, so their common
                    # perpendicular is unique in complex dimension three.
                    add_parallel(a, d, p - m)
        if fact_count() == previous:
            return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("settings", type=int)
    parser.add_argument("state_json", type=Path)
    parser.add_argument("--power-limit", type=int, default=4)
    parser.add_argument("--allow-coincident", action="store_true",
                        help="Allow rays from different Alice settings to coincide")
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    if args.settings < 1 or args.power_limit < 1:
        parser.error("settings and power limit must be positive")
    cores = json.loads(args.state_json.read_text())["cores"]
    results = {}
    for i, core in enumerate(cores):
        conflict = find_obstruction(args.settings, core, args.power_limit, not args.allow_coincident)
        if conflict is not None:
            results[i] = conflict
    report = {"settings": args.settings, "power_limit": args.power_limit,
              "assume_all_rays_distinct": not args.allow_coincident,
              "saved_cores": len(cores), "excluded_count": len(results),
              "excluded_indices_zero_based": sorted(results)}
    if args.details:
        report["contradictions"] = results
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
