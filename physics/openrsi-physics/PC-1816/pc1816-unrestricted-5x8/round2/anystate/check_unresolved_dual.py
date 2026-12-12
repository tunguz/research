#!/usr/bin/env python3
"""Independent check of the final dual weights of unresolved_cg2.py for the E57
orbit [10,11,12,14,16,19] at G = I: round one's search/povm_check.Cone (CVXPY
model, Clarabel) and povm_check.max_weight_feasible (depth-first branch and
bound, different code) search for a POVM-excludable word set of weight > 1.
If none exists, sum(mu) is a lower bound on the fractional POVM cover at I.
NUMERICAL.  Output: results/check_unresolved_dual.json"""
import json
import os
import sys
import time
import warnings

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
import core  # noqa: E402
import povm_check as PC  # noqa: E402
warnings.filterwarnings('ignore')

if __name__ == '__main__':
    d = json.load(open(os.path.join(HERE, 'results', 'unresolved_cg2.json')))
    mu = np.array(d['final_mu'])
    C = PC.Config(core.alice_from('e57', [10, 11, 12, 14, 16, 19]))
    assert [list(w) for w in C.words] == d['words']
    cone = PC.Cone(C, None)
    t = time.time()
    try:
        found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 1.0 + 1e-6, node_limit=3_000_000)
        out = {'sum_mu': float(mu.sum()), 'heavier_than_1_found': found is not None, 'best_weight_found': float(wbest),
               'nodes': nodes, 'sdps': len(cone.cache), 'time': round(time.time() - t, 1), 'complete': True}
    except RuntimeError as e:
        out = {'sum_mu': float(mu.sum()), 'complete': False, 'error': repr(e), 'sdps': len(cone.cache),
               'time': round(time.time() - t, 1)}
    json.dump(out, open(os.path.join(HERE, 'results', 'check_unresolved_dual.json'), 'w'), indent=1)
    print(json.dumps(out))
