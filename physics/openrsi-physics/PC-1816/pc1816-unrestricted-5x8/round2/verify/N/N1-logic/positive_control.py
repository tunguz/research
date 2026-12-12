#!/usr/bin/env python3
"""Positive control for primal_sanity.in_K (NUMERICAL): at G = I/3 every word of
Cabello's configuration e57 [0,10,13,18,21] (I/3 in W per round one and track N)
should be excludable (t* >= 0), so the primal test is not biased towards 'not
excludable'.  Output: positive_control.json"""
import itertools, json, os, sys
import numpy as np
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check as IC
from primal_sanity import in_K, plane
if __name__ == '__main__':
    R, B = IC.build_library('e57')
    R = [np.array([IC.tocomplex(x) for x in r]) for r in R]
    idx = [0, 10, 13, 18, 21]
    ts = []
    for w in itertools.product(range(3), repeat=5):
        Us = [plane(R[B[b][w[x]]]) for x, b in enumerate(idx)]
        st, t = in_K(np.eye(3) / 3, Us)
        ts.append(t)
    res = {'config': ['e57', idx], 'n_words': len(ts), 'min_t': min(ts), 'max_t': max(ts),
           'n_negative_below_1e-7': sum(1 for t in ts if t < -1e-7)}
    json.dump(res, open(os.path.join(HERE, 'positive_control.json'), 'w'), indent=1)
    print(res)
