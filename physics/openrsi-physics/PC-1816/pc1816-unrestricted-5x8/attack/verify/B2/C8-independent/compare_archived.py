#!/usr/bin/env python3
"""Compare the 25 exact B2 cores with the 28 archived numerical 4x11 cores (nonmax/results/
cegar_P4B11_state.json) up to relabelling (permutations of the 4 settings and of the 3 outcomes
inside each setting; 4! * 6^4 = 31104 maps), and test subgraph containment both ways.
Also tests which single-edge-deletion remainders that stayed numerically unrealized in stage A
contain an archived numerical core.  Pure combinatorics (exact); written from scratch.
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
P = 4


def edges_from_json(lst):
    out = set()
    for u, v in lst:
        u, v = tuple(u), tuple(v)
        out.add((u, v) if u < v else (v, u))
    return sorted(out)


def all_perms():
    res = []
    for sp in itertools.permutations(range(P)):
        for ops in itertools.product(list(itertools.permutations(range(3))), repeat=P):
            pi = np.empty(3 * P, dtype=np.int64)
            for x in range(P):
                for i in range(3):
                    pi[3 * x + i] = 3 * sp[x] + ops[x][i]
            res.append(pi)
    return np.array(res)


PI = all_perms()


def adj(E):
    A = np.zeros((3 * P, 3 * P), dtype=bool)
    for (x, i), (y, j) in E:
        A[3 * x + i, 3 * y + j] = A[3 * y + j, 3 * x + i] = True
    return A


def contained(Esmall, Abig):
    """True iff some relabelling maps every edge of Esmall onto an edge of the big graph."""
    a = np.array([3 * x + i for (x, i), _ in Esmall])
    b = np.array([3 * y + j for _, (y, j) in Esmall])
    ok = Abig[PI[:, a], PI[:, b]].all(axis=1)
    return bool(ok.any())


def main():
    ex = json.load(open(os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')))['cores']
    ar = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')))['cores']
    ex = [edges_from_json(c) for c in ex]
    ar = [edges_from_json(c) for c in ar]
    Aex = [adj(c) for c in ex]
    Aar = [adj(c) for c in ar]
    iso, ar_in_ex, ex_in_ar = {}, {}, {}
    for k, C in enumerate(ex):
        for m, D in enumerate(ar):
            if len(C) == len(D) and contained(C, Aar[m]):
                iso.setdefault(k, []).append(m)
            if len(D) <= len(C) and contained(D, Aex[k]):
                ar_in_ex.setdefault(k, []).append(m)
            if len(C) <= len(D) and contained(C, Aar[m]):
                ex_in_ar.setdefault(k, []).append(m)
    # stage A unrealized single-edge deletions
    unreal = []
    pth = os.path.join(HERE, 'stageA.jsonl')
    for line in open(pth):
        r = json.loads(line)
        if r['kind'] == 'drop' and not r['realizable']:
            unreal.append((r['core'], r['drop']))
    drop_contains = {}
    for (k, d) in sorted(unreal):
        T = [f for f in ex[k] if f != ex[k][d]]
        AT = adj(T)
        hits = [m for m, D in enumerate(ar) if len(D) <= len(T) and contained(D, AT)]
        drop_contains[f'{k}:{d}'] = hits
    # numerically minimal exact cores (every single-edge deletion realized in stage A)
    dropreal = {}
    for line in open(pth):
        r = json.loads(line)
        if r['kind'] == 'drop':
            dropreal.setdefault(r['core'], []).append(r['realizable'])
    num_min = sorted(k for k, v in dropreal.items() if all(v))
    out = {'n_exact': len(ex), 'n_archived': len(ar),
           'exact_isomorphic_to_archived': {str(k): v for k, v in iso.items()},
           'archived_core_contained_in_exact_core': {str(k): v for k, v in ar_in_ex.items()},
           'exact_core_contained_in_archived_core': {str(k): v for k, v in ex_in_ar.items()},
           'unrealized_drops': len(unreal),
           'unrealized_drop_remainders_containing_an_archived_core': {k: v for k, v in drop_contains.items() if v},
           'numerically_minimal_exact_cores': num_min,
           'numerically_minimal_and_isomorphic_to_archived': [k for k in num_min if k in iso]}
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, 'compare_archived.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
