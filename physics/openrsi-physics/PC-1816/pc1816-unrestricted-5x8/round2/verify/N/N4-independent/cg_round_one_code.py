#!/usr/bin/env python3
"""Verifier N4 (numerical): fractional POVM cover at G = I with ROUND ONE's code
(search/povm_check.column_generation: CVXPY cone tests + exact branch-and-bound
pricing), NOT track N's fastcg.py.  Alice rays taken from round one's float
library (search/library_sweep).  Usage: python -B cg_round_one_code.py LIB idx OUT.jsonl"""
import json
import os
import sys
import time
import warnings

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
warnings.filterwarnings('ignore')
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402
import povm_check as PC  # noqa: E402

if __name__ == '__main__':
    lib, sidx, out = sys.argv[1], sys.argv[2], sys.argv[3]
    idx = [int(s) for s in sidx.split(',')]
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    t = time.time()
    val, done = PC.column_generation(alice, verbose=True, node_limit=2_000_000)
    rec = {'lib': lib, 'idx': idx, 'round_one_cg_value': float(val), 'complete': bool(done),
           'time': round(time.time() - t, 1)}
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True)
