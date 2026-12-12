#!/usr/bin/env python3
"""Consistency check (verifier N6-logic, NUMERICAL).

Monotonicity facts used (both elementary):
  * A' = A + one basis.  W(A) is a subset of W(A') (K(w') contains K(w'|A)).
  * At a fixed G, frac_cover(A') <= frac_cover(A): a column T of A (a word set
    excluded by one Bob setting) lifts to the column {w' : w'|A in T} of A'
    excluded by the same setting.
So for a seven-basis orbit A' with W(A') = {I/3}, every six-basis subset A has
W(A) = {} or {I/3}, and any FEASIBLE fractional cover of A at I (restricted
master LP value with cone-verified columns) is an upper bound on frac(A') at
I.  Track N's Farley lower bound for A' must not exceed it.

For each seven-basis orbit given on the command line (default: the two
largest claims) and each six-subset: W lmin SOCP (core.solve_W); if I in W,
column generation at G = I (fastcg.run_cg, seeds filtered by the cone test,
time cap per subset) -> restricted LP value (upper bound, columns all cone
feasible) and Farley lower bound.
Output: subset_consistency.jsonl in this folder.
Usage: python subset_consistency.py SECONDS idx7a [idx7b ...]   (idx as 10,11,...)
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
sys.path.insert(0, ANY)

import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402


def main():
    secs = float(sys.argv[1])
    orbits = [[int(t) for t in a.split(',')] for a in sys.argv[2:]]
    out = open(os.path.join(HERE, 'subset_consistency.jsonl'), 'a')
    for idx7 in orbits:
        for drop in idx7:
            idx6 = [b for b in idx7 if b != drop]
            t0 = time.time()
            geo = core.Geo(core.alice_from('e57', idx6))
            r = core.solve_W(geo, objective='lmin')
            rec = {'idx7': idx7, 'idx6': idx6, 'lmin_status': r['status']}
            if r['status'] in core.SOLVED:
                rec['tmax'] = float(r['t'])
                rec['I_in_W'] = bool(r['t'] > 1 / 3 - 1e-7)
            if rec.get('I_in_W'):
                C = PC.Config(core.alice_from('e57', idx6))
                cone = FG.FastCone(C, G=np.eye(3))
                res = FG.run_cg(C, cone, node_budget=10 ** 9, max_iter=10 ** 6, seconds=secs, seed_proj=True,
                                filter_seeds=True)
                cols = res.pop('cols')
                # re-verify every column of the final master with the cone test (upper bound validity)
                bad = 0
                for mk in cols:
                    E = FG.col_elig(cone, mk)
                    if not cone.feasible(E):
                        bad += 1
                res['n_cols'] = len(cols)
                res['n_cols_not_cone_feasible'] = bad
                rec['cg_at_I'] = res
            rec['time'] = round(time.time() - t0, 1)
            print(json.dumps(rec), file=out, flush=True)
            print(json.dumps({k: rec[k] for k in rec if k != 'cg_at_I'}),
                  {k: rec['cg_at_I'][k] for k in ('lp_restricted', 'best_lb', 'complete', 'n_cols_not_cone_feasible')}
                  if 'cg_at_I' in rec else '', flush=True)


if __name__ == '__main__':
    main()
