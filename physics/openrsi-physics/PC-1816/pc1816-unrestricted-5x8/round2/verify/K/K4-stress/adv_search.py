#!/usr/bin/env python3
"""K4-stress step 2: adversarial maximisation of the one-input bad-set measure / proven bound,
with the independent evaluator (indep.py), in spectral regimes the track did not sample
(track: part A s2 >= 0.3 and s3 <= 0.25; part B four spectra with s2 >= 0.7, s3 <= 0.105).

For each (spectrum, rule): Nelder-Mead then Powell on measure_mid (exact azimuth arcs, midpoint in z,
continuous objective, no smoothing) from E-seeded, E'-seeded and random starts, K top outcomes
(K in KS); the best candidates are re-evaluated with measure_quad (adaptive, tangency breakpoints)
and with the track's core.exact_measure.  Checkpoints results/adv_<group>.json after every spectrum.
Usage: adv_search.py <group> [budget_seconds].  NUMERICAL / negative search.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import core as C
import indep as I

GROUPS = {
    'smalls2': [[1, 0.02, 0.002], [1, 0.06, 0.02], [1, 0.15, 0.05], [1, 0.3, 0.12], [1, 0.01, 0.01]],
    'larges3': [[1, 1, 1], [1, 0.9, 0.7], [1, 0.6, 0.55], [1, 1, 0.4], [1, 0.8, 0.3]],
    'vertex': [[1, 17 / 19, 2 / 19], [1, 13 / 15, 2 / 15], [1, 0.999, 0.03], [1, 0.5, 0.0], [1, 1, 0.0]],
}
KS = (2, 3, 5)
RULE_ORDER = {'smalls2': ('asymH', 'pdH', 'symF', 'pdF', 'asymF', 'symH')}


def seed(K, kind, rng, noise):
    Z = np.zeros((K, 2))
    Z[0, 0] = 1.0
    Z[1, 1] = 1.0
    t = np.zeros(K)
    t[0 if kind == 'E' else 1] = 1.0
    x = np.concatenate([Z.ravel(), np.zeros(2 * K), t])
    return x + noise * rng.normal(size=5 * K)


def run_one(s, rule, K, x0, Nz):
    bd = I.bound(rule, s)
    bd = bd if bd > 0 else 1.0          # bound 0 (s3 = 0): maximise the raw measure, which must stay 0
    f = lambda x: -I.measure_mid(I.frame_from_params(x, K, s), rule, s, Nz) / bd
    o1 = minimize(f, x0, method='Nelder-Mead', options=dict(maxfev=400, xatol=1e-7, fatol=1e-9, adaptive=True))
    o2 = minimize(f, o1.x, method='Powell', options=dict(maxfev=400, xtol=1e-7, ftol=1e-10))
    x = o2.x if o2.fun <= o1.fun else o1.x
    return x, -min(o1.fun, o2.fun)


def main():
    group = sys.argv[1]
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 1e9
    t0 = time.time()
    rng = np.random.default_rng(sum(ord(ch) * (i + 1) for i, ch in enumerate(group)))
    out = dict(group=group, KS=KS, records=[], capped=False)
    path = os.path.join(HERE, 'results', 'adv_%s.json' % group)
    for s_raw in GROUPS[group]:
        s = np.array(s_raw, dtype=float)
        for rule in RULE_ORDER.get(group, I.RULES):
            bd = I.bound(rule, s)
            hemi_rule = I.hemi(rule)
            if bd <= 0:
                # bound 0: any frame must have measure 0; test E, E' and a few optimised frames
                pass
            cands = []
            for name, V in (('E', I.frame_E(s)), ('Ep', I.frame_Ep(s))):
                cands.append((I.measure_quad(V, rule, s)[0], V, 'extremal ' + name))
            nrun = 0
            for K in KS:
                starts = [('seedE', seed(K, 'E', rng, 0.05)), ('seedEp', seed(K, 'Ep', rng, 0.05)),
                          ('random', rng.normal(size=5 * K))]
                for tag, x0 in starts:
                    if time.time() - t0 > budget:
                        out['capped'] = True
                        break
                    Nz = int(min(8000, max(1500, (20 if hemi_rule else 40) / bd))) if bd > 0 else 4000
                    x, val = run_one(s, rule, K, x0, Nz)
                    V = I.frame_from_params(x, K, s)
                    assert I.resolves(V, s, 1e-8)
                    cands.append((I.measure_quad(V, rule, s, epsabs=1e-11, epsrel=1e-9)[0], V, 'opt K=%d %s' % (K, tag)))
                    nrun += 1
            cands.sort(key=lambda c: -c[0])
            best = []
            for val, V, desc in cands[:3]:
                mq, err = I.measure_quad(V, rule, s)
                tx = C.exact_measure(V, rule, s, 4000)
                best.append(dict(desc=desc, mid=val, quad=mq, quad_err=err, track_exact_4000=tx,
                                 ratio_quad=(mq / bd if bd > 0 else None),
                                 frame=[[complex(z) for z in row] for row in V]))
            rec = dict(s=list(s), rule=rule, bound=bd, runs=nrun,
                       best_ratio_quad=(max(b['quad'] for b in best) / bd if bd > 0 else None),
                       best_measure_quad=max(b['quad'] for b in best), best=best)
            out['records'].append(rec)
            print('ADV', group, list(np.round(s, 4)), rule, 'bound=%.5g' % bd, 'best_ratio=%s' % rec['best_ratio_quad'],
                  'best_meas=%.3g' % rec['best_measure_quad'], best[0]['desc'], 't=%.0f' % (time.time() - t0), flush=True)
            json.dump(out, open(path, 'w'), indent=1, default=lambda z: [z.real, z.imag] if isinstance(z, complex) else float(z))
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=lambda z: [z.real, z.imag] if isinstance(z, complex) else float(z))


if __name__ == '__main__':
    main()
