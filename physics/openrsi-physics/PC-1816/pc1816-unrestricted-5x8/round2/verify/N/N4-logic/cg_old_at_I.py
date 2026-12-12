#!/usr/bin/env python3
"""Re-run round one's search/povm_check.column_generation (CVXPY cone tests,
exact branch-and-bound pricing; singleton columns kept, which is harmless when
I/3 is in W) at G = I for one configuration.  NUMERICAL.
Alice rays built directly from search/library_sweep (not track N's core.py).
Usage: python cg_old_at_I.py e57 1,10,13,16,19 out.json"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import warnings  # noqa: E402
warnings.filterwarnings('ignore')
import library_sweep as LS  # noqa: E402
import povm_check as PC  # noqa: E402

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    alice = [[rays[i] for i in bases[b]] for b in idx]
    t = time.time()
    val, done = PC.column_generation(alice, verbose=True, node_limit=2_000_000)
    rec = {'lib': lib, 'idx': idx, 'cg_value_at_I_round_one_code': float(val), 'complete': bool(done),
           'time': round(time.time() - t, 1)}
    json.dump(rec, open(sys.argv[3], 'w'), indent=1)
    print(json.dumps(rec), flush=True)
