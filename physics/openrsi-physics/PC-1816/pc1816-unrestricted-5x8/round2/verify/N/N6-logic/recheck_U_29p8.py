#!/usr/bin/env python3
"""Conservative re-check of U for the best weights of the verifier's rerun of
symcg_I on E57 [10,11,12,13,14,16,19] (rerun_symcg_I_..._bestmu.npy).
Farley bound sum(mu)/max(1, U_cons) with robust_U_check.ConsCone (distance
tolerance 1e-6; unclear solver status counted feasible).  NUMERICAL.
Output: recheck_U_29p8.json"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import robust_U_check as R  # noqa: E402
import numpy as np  # noqa: E402


def main():
    idx = [10, 11, 12, 13, 14, 16, 19]
    tol = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-6
    secs = float(sys.argv[2]) if len(sys.argv) > 2 else 600
    mu = np.load(os.path.join(HERE, 'rerun_symcg_I_10-11-12-13-14-16-19_bestmu.npy'))
    C = R.PC.Config(R.core.alice_from('e57', idx))
    R.ConsCone.tol = tol
    cc = R.ConsCone(C, G=np.eye(3))
    t0 = time.time()
    best, bestT, U, nodes, exact = R.FG.price_deadline(C, mu, cc, 10 ** 9, deadline=time.time() + secs)
    out = {'idx': idx, 'tol_dist': tol, 'sum_mu': float(mu.sum()), 'mu_min': float(mu.min()), 'U_conservative': float(U),
           'best': float(best), 'exact': bool(exact), 'nodes': nodes, 'nsolve': cc.nsolve,
           'unclear_counted_feasible': R.ConsCone.unclear, 'farley_lb_conservative': float(mu.sum() / max(1.0, U)),
           'time': round(time.time() - t0, 1), 'label': 'numerical'}
    print(json.dumps(out), flush=True)
    json.dump(out, open(os.path.join(HERE, 'recheck_U_29p8.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
