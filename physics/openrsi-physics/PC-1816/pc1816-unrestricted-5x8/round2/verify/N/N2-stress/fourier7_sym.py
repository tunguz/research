#!/usr/bin/env python3
"""Positive control: seven-basis Fourier configuration at G = I with track N's
FastCone, IPM (analytic-centre) duals and symmetrised columns (the method of
robust_cg --sym / symcg_I).  Expect fractional cover 7.  NUMERICAL."""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress_lib as SL  # noqa
import numpy as np  # noqa
import fastcg as FG  # noqa
import povm_check as PC  # noqa
from cover import maximal_masks  # noqa
from cg_sym import apply_perm  # noqa
from job_controls_unres import fourier7  # noqa


def main():
    C = PC.Config(fourier7())
    nb = len(C.words)
    cone = FG.FastCone(C, G=np.eye(3))
    perms = FG.symmetry_perms(C, nroots=12)
    cols = maximal_masks([1 << i for i in range(nb)] + list(C.candidate_masks(include_free=False)))
    t0 = time.time(); best_lb = 0.0; hist = []
    while time.time() - t0 < 300:
        val, mu = FG.lp_dual_ipm(cols, nb)
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cone, 10 ** 6, deadline=t0 + 300)
        lb = float(mu.sum() / max(1.0, U)); best_lb = max(best_lb, lb)
        hist.append({'lp': val, 'best': best, 'U': U, 'exact': exact, 'lb': lb, 't': round(time.time() - t0, 1)})
        print(json.dumps(hist[-1]), flush=True)
        if exact and best <= 1 + 1e-7:
            best_lb = max(best_lb, val); break
        if bestT is None:
            break
        c = FG.closure(cone, nb, bestT[1])
        cols = maximal_masks(cols + [c] + [apply_perm(c, wp) for wp in perms])
    out = {'n_symmetries': len(perms), 'best_lb': best_lb, 'final_lp': hist[-1]['lp'] if hist else None, 'iters': len(hist), 'hist_tail': hist[-3:]}
    json.dump(out, open(os.path.join(HERE, 'fourier7_sym.json'), 'w'), indent=1)
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    main()
