#!/usr/bin/env python3
"""Independent cross-check of the fast column generation (fastcg.py, Clarabel
cone tests) against round one's search/povm_check.column_generation (CVXPY
cone tests, exact branch-and-bound pricing) at G = I, on configurations whose
W = {I/3}.  NUMERICAL.  Output: results/crosscheck_cg_old.jsonl"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import core  # noqa: E402
import povm_check as PC  # noqa: E402
import warnings  # noqa: E402
warnings.filterwarnings('ignore')

CFGS = [('e57', [0, 10, 11, 12, 13]), ('e57', [0, 10, 11, 12, 14]), ('e57', [0, 1, 10, 12, 14]), ('e57', [1, 10, 13, 16, 19])]

if __name__ == '__main__':
    with open(os.path.join(HERE, 'results', 'crosscheck_cg_old.jsonl'), 'a') as f:
        for lib, idx in CFGS:
            t = time.time()
            val, done = PC.column_generation(core.alice_from(lib, idx), verbose=False, node_limit=2_000_000)
            rec = {'lib': lib, 'idx': idx, 'old_cg_value': float(val), 'complete': bool(done), 'time': round(time.time() - t, 1)}
            f.write(json.dumps(rec) + '\n')
            f.flush()
            print(json.dumps(rec), flush=True)
