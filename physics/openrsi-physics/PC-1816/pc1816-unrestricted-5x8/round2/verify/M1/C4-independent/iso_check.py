#!/usr/bin/env python3
"""Are any of the 29 certified cores relabellings of one another?  Where do the duplicate lazy
images come from?  Own code; reads the track's JSON only."""
import itertools
import json
import os
from collections import Counter, defaultdict

E = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
OUT = os.path.dirname(os.path.abspath(__file__))


def es(lst):
    return frozenset(frozenset((tuple(u), tuple(v))) for u, v in lst)


def canon(edges):
    edges = [tuple(sorted((tuple(u), tuple(v)))) for u, v in edges]
    parts = sorted({w[0] for e in edges for w in e})
    k = len(parts)
    best = None
    for f in itertools.permutations(range(k)):
        sig = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=k):
            pis = dict(zip(parts, perms))
            img = tuple(sorted(tuple(sorted(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]]))))
                               for u, v in edges))
            if best is None or img < best:
                best = img
    return best


def invariant(edges):
    deg = Counter()
    for u, v in edges:
        deg[tuple(u)] += 1
        deg[tuple(v)] += 1
    parts = sorted({w[0] for e in edges for w in e})
    per_setting = sorted(tuple(sorted(deg[(x, i)] for i in range(3))) for x in parts)
    return (len(parts), len(edges), tuple(per_setting))


def main():
    st = json.load(open(os.path.join(E, 'state_5x8_final.json')))
    cores = st['cores']
    groups = defaultdict(list)
    for k, C in enumerate(cores):
        groups[invariant(C)].append(k)
    iso = []
    for inv, ks in groups.items():
        if len(ks) > 1:
            cf = {k: canon(cores[k]) for k in ks}
            byc = defaultdict(list)
            for k in ks:
                byc[cf[k]].append(k)
            for c, kk in byc.items():
                if len(kk) > 1:
                    iso.append(kk)
    # duplicates among lazy images
    li = st['lazy_images']
    seen = defaultdict(list)
    for n, x in enumerate(li):
        seen[es(x['edges'])].append((n, x['core']))
    dups = [v for v in seen.values() if len(v) > 1]
    res = {'isomorphic_core_classes': iso,
           'n_distinct_cores_up_to_relabelling': len(cores) - sum(len(c) - 1 for c in iso),
           'lazy_duplicate_groups': dups,
           'lazy_duplicates_same_core': sum(1 for v in dups if len({c for _, c in v}) == 1),
           'lazy_duplicates_cross_core': sum(1 for v in dups if len({c for _, c in v}) > 1)}
    print(json.dumps(res, indent=1))
    json.dump(res, open(os.path.join(OUT, 'iso_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
