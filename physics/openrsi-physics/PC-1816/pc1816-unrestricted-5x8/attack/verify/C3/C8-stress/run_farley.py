#!/usr/bin/env python3
"""Re-run track C3's best-first column generation with Farley bounds
(families/cg_farley.py logic, same pricing routine) at G = I, keep the dual
vector of the best Farley iteration, and verify it independently:
max over feasible T of (mu/U)(T) <= 1 with c8_lib.verify_dual.
Usage: python -B run_farley.py NAME BUDGET MAXITER MINUTES OUTJSON"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402
import cg_farley as CF  # noqa: E402  (families module, read-only)


def main():
    import povm_check as PC
    nm, budget, max_iter, minutes, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
    al = L.load_cfg(nm)
    C = L.FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, None)
    ms = C.candidate_masks(include_free=False)
    cols = L.FC.maximal_masks(list(ms) + [1 << i for i in range(nb)])
    best_lb, best_mu, best_U = 0.0, None, None
    t0 = time.time()
    hist = []
    complete = False
    for it in range(max_iter):
        val, mu = PC.lp_dual(cols, nb)
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, budget)
        lb = float(mu.sum() / max(1.0, U))
        if lb > best_lb:
            best_lb, best_mu, best_U = lb, mu.copy(), max(1.0, U)
        hist.append({'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U), 'exact': exact,
                     'farley_lb': lb, 'time': round(time.time() - t0, 1)})
        print(json.dumps(hist[-1]), flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            break
        if bestT is not None and best > 1 + 1e-7:
            cols = L.FC.maximal_masks(cols + [L.RE.closure_of(cone, nb, bestT[1])])
        if time.time() - t0 > minutes * 60:
            break
    rec = {'name': nm, 'complete': complete, 'best_lb': best_lb, 'best_U': best_U, 'hist': hist,
           'mu_support': {str(int(w)): float(best_mu[w]) for w in range(nb) if best_mu[w] > 1e-9}}
    json.dump(rec, open(outp, 'w'), indent=1)
    gens = L.Gens(al, np.eye(3))
    rec['mask_cross_check'] = L.cross_check_masks(al, None, gens)
    v = L.verify_dual(gens, best_mu / best_U)
    rec['verify_scaled_mu'] = v
    json.dump(rec, open(outp, 'w'), indent=1)
    print(nm, 'best Farley', best_lb, 'U', best_U, 'verify', {k: v[k] for k in v if k != 'violations'}, v['violations'][:5], flush=True)


if __name__ == '__main__':
    main()
