#!/usr/bin/env python3
"""Round one's best-first Farley column generation (attack/povm/families/cg_farley.run)
at G = I for one configuration; output and log go to this folder only.  NUMERICAL.
Usage: python farley_at_I.py e57 0,1,10,12,14 minutes"""
import json
import os
import sys

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
sys.path.insert(0, os.path.join(ROOT, 'attack/povm/families'))
import numpy as np  # noqa: E402
import library_sweep as LS  # noqa: E402
import cg_farley as CF  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    minutes = float(sys.argv[3])
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    al = [[np.array(rays[i]) for i in bases[b]] for b in idx]
    tag = '%s_%s' % (lib, '-'.join(map(str, idx)))
    with open(os.path.join(HERE, 'farley_%s.log' % tag), 'w') as log:
        res = CF.run(al, None, node_budget=20000, max_iter=200, minutes=minutes, log=log)
    res.pop('int_cols', None)
    res['lib'], res['idx'] = lib, idx
    res['hist'] = res['hist'][-3:]
    json.dump(res, open(os.path.join(HERE, 'farley_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({k: res[k] for k in res if k != 'hist'}), flush=True)
