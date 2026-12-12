#!/usr/bin/env python3
"""Full column generation at G = I (copy of search/povm_check.column_generation
that keeps the final dual), then independent dual verification.
Usage: python -B run_fullcg.py OUTJSON NAME [NAME ...]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def main():
    import povm_check as PC
    outp = sys.argv[1]
    out = {}
    for nm in sys.argv[2:]:
        al = L.load_cfg(nm)
        C = L.FC.Config(al)
        nb = len(C.words)
        cols = L.FC.maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
        cone = PC.Cone(C, None)
        t = time.time()
        done = False
        for it in range(200):
            val, mu = PC.lp_dual(cols, nb)
            try:
                found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 1.0, node_limit=300_000)
            except RuntimeError:
                break
            if found is None:
                done = True
                break
            T, E = found
            cols = L.FC.maximal_masks(cols + [L.RE.closure_of(cone, nb, E)])
        rec = {'lp': float(val), 'complete': done, 'iters': it, 'time_cg': round(time.time() - t, 1),
               'mu_support': {str(int(w)): float(mu[w]) for w in range(nb) if mu[w] > 1e-9}}
        gens = L.Gens(al, np.eye(3))
        rec['mask_cross_check'] = L.cross_check_masks(al, None, gens)
        rec['verify'] = L.verify_dual(gens, mu)
        out[nm] = rec
        json.dump(out, open(outp, 'w'), indent=1)
        print(nm, 'lp', val, 'complete', done, 'verify', {k: v for k, v in rec['verify'].items() if k != 'violations'},
              rec['verify']['violations'][:3], flush=True)


if __name__ == '__main__':
    main()
