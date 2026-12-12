#!/usr/bin/env python3
"""Verifier N5: own column generation at G = I (fractional cover over all Bob POVMs). NUMERICAL."""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import n5lib as N

if __name__ == '__main__':
    jobs = [('e57', [0, 10, 11, 12, 13]), ('e57', [0, 10, 11, 12, 14]), ('real2', [0, 22, 23, 24, 25])]
    out = os.path.join(HERE, 'fixed_I_covers.jsonl')
    log = open(os.path.join(HERE, 'run_fixed.log'), 'a')
    for lib, idx in jobs:
        cfg = N.Cfg(N.library_alice(lib, idx))
        print('START', lib, idx, 'lines', cfg.nl, 'planes', len(cfg.prays), file=log, flush=True)
        res = N.cg_fixed(cfg, np.eye(3), seconds=420, log=log)
        ct = res.pop('ct'); cols = res.pop('cols')
        d = np.array(ct.dists)
        res.update(lib=lib, idx=idx, n_dist_le_1e8=int((d <= 1e-8).sum()), n_dist_1e8_1e6=int(((d > 1e-8) & (d <= 1e-6)).sum()),
                   n_dist_1e6_1e3=int(((d > 1e-6) & (d <= 1e-3)).sum()), n_dist_gt_1e3=int((d > 1e-3).sum()),
                   max_feasible_dist=float(d[d <= 1e-6].max()) if (d <= 1e-6).any() else None,
                   min_infeasible_dist=float(d[d > 1e-6].min()) if (d > 1e-6).any() else None, n_final_cols=len(cols))
        with open(out, 'a') as f:
            f.write(json.dumps(res) + '\n')
        print('DONE', json.dumps(res), file=log, flush=True)
