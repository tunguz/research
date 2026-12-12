#!/usr/bin/env python3
"""Cross-check (not part of the independent path): compare the per-subset word
clause sets of lib_check.py with those of followup/check_eisenstein_products.py.

Convention bridge: Astra's code tests HERMITIAN orthogonality between an Alice
'ray' r and Bob's vector, so her Alice index j physically means Alice measures
conj(basis_j) on Phi_3.  lib_check.py uses the physical bilinear test directly.
So for every Alice subset S (physical, lib_check indexing) we compare
lib_check clauses(S) with Astra's word_clauses(conj(S)), after mapping Bob basis
indices between the two ray lists.  Run with python -B (no bytecode written).
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / 'followup'))
sys.path.insert(0, str(ROOT / 'search'))
import lib_check as L                                   # noqa: E402
import check_eisenstein_products as A                    # noqa: E402
from e57_search import bases_of, e57                     # noqa: E402
from zw import to_complex                                # noqa: E402


def main():
    R, B, Z = L.build()
    ar = e57()
    orth, ab = bases_of(ar)
    cnt = len(ab)
    assert cnt == len(B) == 22
    mine_c = [L.to_c(v) for v in R]
    astra_c = [np.array(to_complex(v)) for v in ar]

    def same_ray(u, v):
        return abs(abs(np.vdot(u, v)) - np.linalg.norm(u) * np.linalg.norm(v)) < 1e-9
    ray_map = {}
    for i, u in enumerate(mine_c):
        js = [j for j, v in enumerate(astra_c) if same_ray(u, v)]
        assert len(js) == 1
        ray_map[i] = js[0]
    conj_ray = {}
    for i, u in enumerate(mine_c):
        js = [j for j, v in enumerate(astra_c) if same_ray(np.conj(u), v)]
        assert len(js) == 1
        conj_ray[i] = js[0]
    astra_basis_index = {frozenset(t): k for k, t in enumerate(ab)}
    bob_map = [astra_basis_index[frozenset(ray_map[i] for i in t)] for t in B]
    alice_map = [astra_basis_index[frozenset(conj_ray[i] for i in t)] for t in B]
    allowed = [sum(1 << (b * cnt + y) for y, basis in enumerate(ab)
                   for b, other in enumerate(basis) if not orth[ray][other])
               for ray in range(len(ar))]
    out = {'ray_order_identical': all(ray_map[i] == i for i in ray_map),
           'bob_basis_map_identity': bob_map == list(range(22)),
           'alice_map_is_conjugation_permutation': alice_map}
    for a in (4, 5, 6):
        agree = n = unb_m = unb_a = 0
        for S in itertools.combinations(range(22), a):
            n += 1
            excl = L.exclusion_matrix(S, B, Z)
            blocked_m = not excl.any(axis=1).all()
            mine = None if blocked_m else {
                sum(1 << bob_map[y] for y in range(22) if (m >> y) & 1) for m in L.clause_rows(excl)}
            theirs = A.word_clauses([ab[alice_map[x]] for x in S], allowed, cnt)
            unb_m += mine is not None
            unb_a += theirs is not None
            agree += (mine == theirs)
        out[f'alice_size_{a}'] = {'subsets': n, 'clause_sets_identical': agree,
                                  'unblocked_lib_check': unb_m, 'unblocked_astra': unb_a}
        print(json.dumps({a: out[f'alice_size_{a}']}), flush=True)
    print(json.dumps(out))


if __name__ == '__main__':
    main()
