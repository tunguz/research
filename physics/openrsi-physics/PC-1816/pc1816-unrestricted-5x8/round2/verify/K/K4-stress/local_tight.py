#!/usr/bin/env python3
"""K4-stress step 7: local attack around frames that ATTAIN (or nearly attain) a bound -- the place
where an error in a proven bound would show up first.  For each (spectrum, rule, tight frame):
random perturbations in the complete K-outcome family (K = 2, 3, 4; scales 1e-1 .. 1e-4) and
Nelder-Mead from the tight frame; every candidate is evaluated with the adaptive quadrature.
Writes results/local_tight.json.  NUMERICAL / negative search.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import indep as I


def x_two(K, q_plus_frac):
    """params of the frame (p=s1,h=+z,q+) , (p=s2,h=-z,q-) padded with K-2 empty outcomes."""
    Z = np.zeros((K, 2)); Z[0, 0] = 1; Z[1, 1] = 1
    t = np.zeros(K); t[0] = np.sqrt(q_plus_frac); t[1] = np.sqrt(1 - q_plus_frac)
    return np.concatenate([Z.ravel(), np.zeros(2 * K), t])


CASES = [
    # (label, spectrum, rule, q_plus fraction of s3 for the tight two-outcome frame)
    ('symH E (tight, any spectrum)', [1, 0.6, 0.2], 'symH', 1.0),
    ('symH E small s2', [1, 0.02, 0.004], 'symH', 1.0),
    ('asymF two-outcome tight s1>s2', [1, 0.5, 0.3], 'asymF', None),
    ('asymF two-outcome tight s1>s2', [1, 0.02, 0.002], 'asymF', None),
    ('pdF E-prime on curve s2^2=s3(s1+s3)', [1, float(np.sqrt(0.4 * 1.4)), 0.4], 'pdF', 0.0),
    ('pdF E-prime on curve s2^2=s3(s1+s3)', [1, float(np.sqrt(0.05 * 1.05)), 0.05], 'pdF', 0.0),
    ('symF E-prime at s2=s3', [1, 0.3, 0.3], 'symF', 0.0),
    ('asymH E near-tight small s2', [1, 0.005, 0.001], 'asymH', 1.0),
    ('pdH E near-tight small s2', [1, 0.005, 0.001], 'pdH', 1.0),
    ('asymF two-outcome tight s1=s2', [1, 1, 0.15], 'asymF', 0.5),
    ('pdF two-outcome tight s1=s2', [1, 1, 0.15], 'pdF', 0.3),
]


def main():
    rng = np.random.default_rng(5150)
    t0 = time.time()
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 400
    recs = []
    per_case = budget / len(CASES)
    for label, s_raw, rule, qpf in CASES:
        tc = time.time()
        s = np.array(s_raw, dtype=float)
        s1, s2, s3 = s
        bd = I.bound(rule, s)
        if qpf is None:                      # asymF construction: q- = s2^2/(s1+s3)
            qpf = 1 - (s2 ** 2 / (s1 + s3)) / s3
        base = {}
        best = (-1, None)
        n_eval = 0
        for K in (2, 3, 4):
            x0 = x_two(K, qpf)
            V0 = I.frame_from_params(x0, K, s)
            r0 = I.measure_quad(V0, rule, s, 1e-12, 1e-10)[0] / bd
            base[K] = r0
            for scale in (1e-1, 1e-2, 1e-3, 1e-4):
                for _ in range(12):
                    if time.time() - tc > per_case:
                        break
                    x = x0 + scale * rng.normal(size=5 * K)
                    r = I.measure_quad(I.frame_from_params(x, K, s), rule, s, 1e-12, 1e-10)[0] / bd
                    n_eval += 1
                    if r > best[0]:
                        best = (r, 'K=%d scale=%g' % (K, scale))
            if time.time() - tc < per_case:
                Nz = int(min(8000, max(1500, 40 / bd)))
                f = lambda x: -I.measure_mid(I.frame_from_params(x, K, s), rule, s, Nz) / bd
                o = minimize(f, x0 + 1e-3 * rng.normal(size=5 * K), method='Nelder-Mead',
                             options=dict(maxfev=300, adaptive=True))
                r = I.measure_quad(I.frame_from_params(o.x, K, s), rule, s, 1e-12, 1e-10)[0] / bd
                n_eval += 1
                if r > best[0]:
                    best = (r, 'K=%d NM' % K)
        rec = dict(label=label, s=list(s), rule=rule, bound=bd, base_ratio=base, best_perturbed_ratio=best[0],
                   best_from=best[1], n_eval=n_eval, seconds=time.time() - tc)
        recs.append(rec)
        print('LOCAL', label, list(np.round(s, 4)), rule, 'base=%s' % {k: round(v, 12) for k, v in base.items()},
              'best=%.13f' % best[0], best[1], 'n=%d' % n_eval, flush=True)
    out = dict(records=recs, max_ratio=max(r['best_perturbed_ratio'] for r in recs),
               max_base=max(max(r['base_ratio'].values()) for r in recs), seconds=time.time() - t0)
    print('LOCAL_SUMMARY max ratio %.15f' % out['max_ratio'], flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'local_tight.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
