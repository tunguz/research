#!/usr/bin/env python3
"""Cross-check (not independent): per-subset comparison of the unblocked Alice sets
found by stress_check.py with those of attack/povm/verify/lib_check.py (same basis order,
verified by comparing stored exponent tuples).  Also checks per-subset survivor counts.
Usage: python -B compare_lists.py DIR"""
import itertools, json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'povm' / 'verify'))
sys.path.insert(0, str(HERE))
import lib_check as L
import stress_check as SC
d = Path(sys.argv[1])
rep = json.load(open(d / 'stress_results.json'))
R, B, Z = L.build()
assert [[list(R[i]) for i in t] for t in B] == rep['bases_as_exponent_tuples']
rays, bases, NZ = SC.build_library()
M = SC.Model(rays, bases, NZ)
out = {}
for a in (4, 5, 6):
    unb = []
    mism = 0
    for S in itertools.combinations(range(22), a):
        excl = L.exclusion_matrix(S, B, Z)
        surv_L = int((~excl.any(axis=1)).sum())
        surv_M, _ = M.survivors(S)
        mism += surv_L != surv_M
        if surv_L == 0:
            unb.append(list(S))
    mine = rep.get(f'unblocked_{a}_subsets', [])
    out[a] = {'survivor_count_mismatches': mism, 'unblocked_lists_equal': sorted(map(tuple, unb)) == sorted(map(tuple, mine)),
              'n_unblocked': len(unb)}
    print(json.dumps({a: out[a]}), flush=True)
