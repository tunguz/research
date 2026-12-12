#!/usr/bin/env python3
"""Does round one's column_generation hit its 2,000,000-node limit on e57 [0,1,10,12,14]
(the track's 'third case')?  Also the fast CG value there.  NUMERICAL."""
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
lib, idx = 'e57', [0, 1, 10, 12, 14]
al = core.alice_from(lib, idx)
f = open(os.path.join(OUT, 'results', 'crosscheck_cg_rerun.jsonl'), 'a')
t = time.time()
C = PC.Config(al)
res = FG.run_cg(C, FG.FastCone(C, G=np.eye(3)), seed_proj=True, seconds=600)
rec = {'lib': lib, 'idx': idx, 'method': 'fastcg', 'value': res['best_lb'], 'complete': res['complete'], 'time': round(time.time() - t, 1)}
f.write(json.dumps(rec) + '\n'); f.flush(); print(json.dumps(rec), flush=True)
t = time.time()
try:
    val, done = PC.column_generation(al, verbose=False, node_limit=2_000_000)
    rec = {'lib': lib, 'idx': idx, 'method': 'round_one_column_generation', 'value': float(val), 'complete': bool(done), 'time': round(time.time() - t, 1)}
except RuntimeError as e:
    rec = {'lib': lib, 'idx': idx, 'method': 'round_one_column_generation', 'error': str(e), 'time': round(time.time() - t, 1)}
f.write(json.dumps(rec) + '\n'); f.flush(); print(json.dumps(rec), flush=True)
