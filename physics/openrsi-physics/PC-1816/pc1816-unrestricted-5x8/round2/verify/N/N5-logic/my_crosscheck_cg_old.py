#!/usr/bin/env python3
"""Re-run of track N's crosscheck_cg_old.py (round one's povm_check.column_generation,
CVXPY cone tests, exact DFS pricing, G = I) on the first two configurations, plus the
track's fast CG (fastcg.run_cg, Clarabel direct) on the same configurations.
Writes only into this folder.  NUMERICAL."""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TRACK)
import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
import warnings  # noqa: E402
warnings.filterwarnings('ignore')

CFGS = [('e57', [0, 10, 11, 12, 13]), ('e57', [0, 10, 11, 12, 14])]

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'both'
    with open(os.path.join(OUT, 'results', 'crosscheck_cg_rerun.jsonl'), 'a') as f:
        for lib, idx in CFGS:
            al = core.alice_from(lib, idx)
            if which in ('both', 'fast'):
                t = time.time()
                C = PC.Config(al)
                cone = FG.FastCone(C, G=np.eye(3))
                res = FG.run_cg(C, cone, seed_proj=True, seconds=600)
                rec = {'lib': lib, 'idx': idx, 'method': 'fastcg', 'value': res['best_lb'], 'lp_restricted': res['lp_restricted'],
                       'complete': res['complete'], 'ncols': len(res['cols']), 'time': round(time.time() - t, 1)}
                f.write(json.dumps(rec) + '\n'); f.flush(); print(json.dumps(rec), flush=True)
            if which in ('both', 'old'):
                t = time.time()
                try:
                    val, done = PC.column_generation(al, verbose=False, node_limit=2_000_000)
                    rec = {'lib': lib, 'idx': idx, 'method': 'round_one_column_generation', 'value': float(val), 'complete': bool(done),
                           'time': round(time.time() - t, 1)}
                except RuntimeError as e:
                    rec = {'lib': lib, 'idx': idx, 'method': 'round_one_column_generation', 'error': str(e), 'time': round(time.time() - t, 1)}
                f.write(json.dumps(rec) + '\n'); f.flush(); print(json.dumps(rec), flush=True)
