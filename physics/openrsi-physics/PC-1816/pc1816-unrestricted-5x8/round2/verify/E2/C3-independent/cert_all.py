#!/usr/bin/env python3
"""Exact Q(i) certificates for EVERY numerically dead word found by
dead_indep.py (SCS), with a better-scaled margin SDP (CVXPY + Clarabel):
  max s  s.t.  B_t^dag H B_t >= s I_2 (B_t orthonormal columns),
               tr H <= -s,  -I <= H <= I.
(s > 0 exists for every word whose min trace is negative: H* + eps I.)
Then round to Q(i) with denominator D and check exactly with the exact
checker of dead_indep.py (own Gaussian-rational arithmetic), for H on the
rays and conj(H) on the conjugated rays."""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dead_indep as D


def margin2(wd):
    H = cp.Variable((3, 3), hermitian=True)
    s = cp.Variable()
    cons = [H << np.eye(3), H >> -np.eye(3), cp.real(cp.trace(H)) <= -s]
    for a, others in wd:
        B = D.numeric_B(others)
        M = B.conj().T @ H @ B
        cons.append((M + M.H) / 2 - s * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    return s.value, H.value, prob.status


def main():
    d = json.load(open(os.path.join(HERE, 'dead_indep_out.json')))
    out = []
    t0 = time.time()
    for o in d['orbits']:
        orb = o['idx']
        rec = {'idx': orb, 'n_dead_numerical_scs': o['n_dead_numerical_scs'], 'words': []}
        for w, v in o['dead_words_scs']:
            wd = D.word_data(orb, w)
            s, Hn, st = margin2(wd)
            r = {'word': w, 'scs_min_trace': v, 'margin': None if s is None else float(s), 'status': st, 'exact_verified': False}
            if s is not None and s > 0:
                for den in (100, 1000, 10000, 100000, 1000000):
                    H = D.round_H(Hn, den)
                    ok, info = D.exact_check(H, wd)
                    ok2, _ = D.exact_check(D.conjH(H), D.conj_wd(wd))
                    if ok and ok2:
                        r.update({'exact_verified': True, 'den': den, 'info': info,
                                  'H': [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)]})
                        break
            rec['words'].append(r)
        rec['n_dead_exact_own'] = sum(1 for r in rec['words'] if r['exact_verified'])
        out.append(rec)
        print(orb, 'dead(scs)', rec['n_dead_numerical_scs'], 'exact(own)', rec['n_dead_exact_own'],
              'dens', sorted(set(r.get('den') for r in rec['words'] if r['exact_verified'])), '%.0fs' % (time.time() - t0), flush=True)
    json.dump(out, open(os.path.join(HERE, 'cert_all_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
