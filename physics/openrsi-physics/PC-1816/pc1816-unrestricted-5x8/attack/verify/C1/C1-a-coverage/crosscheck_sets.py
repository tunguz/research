#!/usr/bin/env python3
"""Cross-checks for C1-a (run after indep_library_check.py).

1. Map my basis indices to lib_check.py's by exact projective identity of the
   rays (complex floats only to MATCH rays; tolerances irrelevant since the 57
   rays are pairwise far apart) and compare the full lists of unblocked 5- and
   6-subsets (not just their counts).
2. Re-verify the brute-force minimum-cover result with a pure-Python
   itertools enumeration (no numpy) for every unblocked subset: no cover of
   size <= budget (8 for 5-subsets, 7 for 6-subsets) and count of size-9 covers.
3. Planted mutation (sanity of the decision procedure): delete one Bob basis
   from the library and confirm the 5x9 positive control disappears.
Usage: python -B crosscheck_sets.py indep_library_check_results.json OUT.json
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
LIBDIR = HERE.parents[2] / 'povm' / 'verify'
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(LIBDIR))
import indep_library_check as M      # noqa: E402  (mine)
import lib_check as L                # noqa: E402  (track C1)


def to_complex_mine(v):
    return np.array([complex(float(a), float(b) * 3 ** 0.5) for a, b in v])


def main(res_path, out_path):
    res = json.load(open(res_path))
    vecs, R, sizes, HZ, BZ, B = M.build()
    LR, LB, LZ = L.build()
    mc = [to_complex_mine(v) for v in R]
    lc = [L.to_c(v) for v in LR]

    def same(u, v):
        return abs(abs(np.vdot(u, v)) - np.linalg.norm(u) * np.linalg.norm(v)) < 1e-9
    rmap = {}
    for i, u in enumerate(mc):
        js = [j for j, v in enumerate(lc) if same(u, v)]
        assert len(js) == 1
        rmap[i] = js[0]
    lidx = {frozenset(t): k for k, t in enumerate(LB)}
    bmap = [lidx[frozenset(rmap[i] for i in t)] for t in B]
    out = {'ray_map_identity': all(rmap[i] == i for i in rmap), 'basis_map': bmap}

    # 1. unblocked lists
    for a in (5, 6):
        mine = None
        for rec in res['shapes']:
            if rec['shape'][0] == a and 'unblocked_subsets' in rec:
                mine = {tuple(sorted(bmap[x] for x in S)) for S in rec['unblocked_subsets']}
                break
        theirs = set()
        for S in itertools.combinations(range(22), a):
            excl = L.exclusion_matrix(S, LB, LZ)
            if excl.any(axis=1).all():
                theirs.add(S)
        out[f'unblocked_{a}_identical_sets'] = (mine == theirs)
        out[f'unblocked_{a}_counts'] = [len(mine), len(theirs)]

    # 2. pure-Python min cover re-verification on my exclusion sets
    def exsets(S):
        return M_ex(S, R, BZ, B)

    def popc(x):
        return bin(x).count('1')
    summary = {}
    for a, budget in ((5, 8), (6, 7)):
        rec = [r for r in res['shapes'] if r['shape'] == [a, budget]][0]
        n_ok = 0
        n9 = []
        for S in rec['unblocked_subsets']:
            cl = sorted(set(exsets(S)), key=popc)
            # any cover of size <= budget? (check size == budget suffices: supersets of covers are covers)
            found = False
            for c in itertools.combinations(range(22), budget):
                m = 0
                for y in c:
                    m |= 1 << y
                if all(m & e for e in cl):
                    found = True
                    break
            n_ok += (not found)
            cnt9 = 0
            for c in itertools.combinations(range(22), 9):
                m = 0
                for y in c:
                    m |= 1 << y
                if all(m & e for e in cl):
                    cnt9 += 1
            n9.append(cnt9)
        summary[f'{a}x{budget}'] = {'unblocked': len(rec['unblocked_subsets']),
                                    'no_cover_within_budget_pure_python': n_ok,
                                    'size9_cover_counts_hist': {str(k): n9.count(k) for k in sorted(set(n9))}}
        print(json.dumps(summary[f'{a}x{budget}']), flush=True)
    out['pure_python_min_cover'] = summary

    # 3. planted mutation: remove each of the 9 Bob bases of the positive control from the library
    S0 = [0, 10, 13, 18, 21]
    cl0 = set(exsets(S0))
    mut = {}
    for drop in range(1, 10):
        cl = {e & ~(1 << drop) for e in cl0}
        blocked = any(e == 0 for e in cl)
        mut[drop] = 'blocked (no game in mutated library)' if blocked else 'unblocked'
    out['mutation_drop_one_bob_basis_from_library'] = mut
    json.dump(out, open(out_path, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'basis_map'}))


def M_ex(S, R, BZ, B):
    settings = [B[x] for x in S]
    out = []
    for word in itertools.product(*settings):
        s = 0
        for y, t in enumerate(B):
            if all(any(BZ[r][t[b]] for r in word) for b in range(3)):
                s |= 1 << y
        out.append(s)
    return out


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
