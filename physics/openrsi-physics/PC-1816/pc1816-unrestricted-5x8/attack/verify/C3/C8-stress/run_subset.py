#!/usr/bin/env python3
"""Reproduce a subset lower bound of track C3 (same subset rule and CG routine)
and verify its final dual vector independently (c8_lib.verify_dual).
Usage: python -B run_subset.py NAME SIZE SEED STATE(I|W) OUTJSON
Numerical (Clarabel SDP, HiGHS LP); the verification uses a different SDP."""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def main():
    nm, size, seed, state, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
    al = L.load_cfg(nm)
    C = L.FC.Config(al)
    r = L.load_res(nm)
    G = None if state == 'I' else L.wpoint_G(r)
    S, crit = L.subset_rule(C, size, seed)
    t = time.time()
    rec = {'name': nm, 'size': size, 'seed': seed, 'state': state, 'S': S, 'critical': crit}
    try:
        val, done, it, mu, cols = L.cg_subset_mu(al, G, S)
        rec.update({'lp': float(val), 'complete': bool(done), 'iters': it, 'time_cg': round(time.time() - t, 1)})
    except RuntimeError as e:
        rec.update({'lp': None, 'complete': False, 'error': repr(e)})
        json.dump(rec, open(outp, 'w'), indent=1)
        return
    Gm = np.eye(3) if G is None else G
    gens = L.Gens(al, Gm)
    rec['mask_cross_check'] = L.cross_check_masks(al, G, gens)
    rec['mu_support'] = {str(int(w)): float(mu[w]) for w in range(len(mu)) if mu[w] > 1e-9}
    rec['sum_mu'] = float(mu.sum())
    print(nm, 'lp', rec['lp'], 'complete', done, 'sum mu', mu.sum(), 'support', len(rec['mu_support']), flush=True)
    json.dump(rec, open(outp, 'w'), indent=1)
    v = L.verify_dual(gens, mu)
    rec['verify'] = v
    json.dump(rec, open(outp, 'w'), indent=1)
    print(nm, 'verify', {k: v[k] for k in v if k != 'violations'}, 'violations', v['violations'][:5], flush=True)


if __name__ == '__main__':
    main()
