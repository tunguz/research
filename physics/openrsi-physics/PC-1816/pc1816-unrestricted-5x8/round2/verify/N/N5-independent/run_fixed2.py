#!/usr/bin/env python3
"""Verifier N5 (extra): own CG at G = I for the two cases round one's code did not finish
(e57 [0,1,10,12,14]: node limit; e57 [1,10,13,16,19]: never ran).  Track fast-CG: 12 and 23.  NUMERICAL."""
import json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import n5lib as N
if __name__ == '__main__':
    log = open(os.path.join(HERE, 'run_fixed2.log'), 'a')
    for lib, idx in [('e57', [1, 10, 13, 16, 19]), ('e57', [0, 1, 10, 12, 14])]:
        cfg = N.Cfg(N.library_alice(lib, idx))
        print('START', lib, idx, file=log, flush=True)
        res = N.cg_fixed(cfg, np.eye(3), seconds=400, log=log)
        ct = res.pop('ct'); res.pop('cols')
        d = np.array(ct.dists)
        res.update(lib=lib, idx=idx, max_feasible_dist=float(d[d <= 1e-6].max()) if (d <= 1e-6).any() else None,
                   min_infeasible_dist=float(d[d > 1e-6].min()) if (d > 1e-6).any() else None)
        with open(os.path.join(HERE, 'fixed_I_covers.jsonl'), 'a') as f:
            f.write(json.dumps(res) + '\n')
        print('DONE', json.dumps(res), file=log, flush=True)
