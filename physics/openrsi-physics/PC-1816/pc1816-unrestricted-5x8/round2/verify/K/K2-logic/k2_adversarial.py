#!/usr/bin/env python3
"""K2 adversarial maximisation of the single-input bad-set measure on H at threshold 1/2 (NUMERICAL).

Objective: ratio = mu_H(B) / (s3/s1), mu_H computed exactly in z along meridians (k2_core), midpoint
rule in phi with NPHI_OPT nodes during optimisation; every final frame is re-evaluated at 20000 and
40000 azimuths (offset grids) to filter quadrature artefacts.  Families: rank-one POVMs with K outcomes
(complete physical family, K x 3 isometry) and the relaxed data family (K x 2 isometry + softmax q),
starts random or near the extremal frame E.  Powell + Nelder-Mead polish.
Usage: k2_adversarial.py <part 0|1> ; writes adv_part<k>.json (checkpointed after each spectrum).
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import k2_core as K  # noqa: E402

NPHI_OPT = 256
SPECTRA = [[1, 1, .05], [1, .96, .05], [1, .895, .105], [1, .7, .05], [1, .5, .3],
           [1, 1, .3], [1, .98, .02], [1, .6, .45], [1, .2, .1], [1, .95, .2]]


def ratio_of(V, s, nphi, offset=0.5):
    p, h, q, q0 = K.frame_data(V)
    if len(p) == 0:
        return 0.0
    return K.bad_measure_H(p, h, q / p, nphi, offset) / (s[2] / s[0])


def build(fam, x, Kk, s):
    if fam == 'povm':
        return K.rank1_povm_frame(x, Kk, s)
    return K.relaxed_data(x, Kk, s)


def near_E_x(fam, Kk, rng, scale):
    if fam == 'povm':
        Z = np.zeros((Kk, 3), complex)
        Z[0] = [1 / np.sqrt(2), 0, 1 / np.sqrt(2)]
        Z[1] = [1 / np.sqrt(2), 0, -1 / np.sqrt(2)]
        Z[2] = [0, 1, 0]
        x = np.concatenate([Z.real.ravel(), Z.imag.ravel()])
    else:
        Z = np.zeros((Kk, 2), complex)
        if Kk >= 3:
            Z[0] = [1 / np.sqrt(2), 0]
            Z[1] = [1 / np.sqrt(2), 0]
            Z[2] = [0, 1]
            th = np.full(Kk, -12.0)
            th[0] = th[1] = 0.0
        else:
            Z[0] = [1, 0]
            Z[1] = [0, 1]
            th = np.array([0.0, -12.0])
        x = np.concatenate([Z.real.ravel(), Z.imag.ravel(), th])
    return x + scale * rng.normal(size=x.size)


def run_one(fam, Kk, s, x0):
    f = lambda x: -ratio_of(build(fam, x, Kk, s), s, NPHI_OPT)
    o = minimize(f, x0, method='Powell', options=dict(maxfev=2500, xtol=1e-7, ftol=1e-10))
    o2 = minimize(f, o.x, method='Nelder-Mead', options=dict(maxfev=1500, xatol=1e-9, fatol=1e-12))
    x = o2.x if o2.fun <= o.fun else o.x
    V = build(fam, x, Kk, s)
    return V, -min(o.fun, o2.fun)


def main():
    part = int(sys.argv[1])
    rng = np.random.default_rng(4242 + part)
    out = dict(part=part, nphi_opt=NPHI_OPT, spectra=[])
    t0 = time.time()
    for si, s_raw in enumerate(SPECTRA):
        if si % 2 != part:
            continue
        s = np.array(s_raw, float)
        recs = []
        for fam, Ks in (('relaxed', (2, 3, 4, 5, 6)), ('povm', (3, 4, 5, 6))):
            for Kk in Ks:
                starts = [('random', None)] * 6 + [('nearE0.02', 0.02), ('nearE0.1', 0.1), ('nearE0.3', 0.3)]
                for tag, sc in starts:
                    if tag == 'random':
                        x0 = rng.normal(size=(6 * Kk if fam == 'povm' else 5 * Kk))
                    else:
                        x0 = near_E_x(fam, Kk, rng, sc)
                    V, r_opt = run_one(fam, Kk, s, x0)
                    r20 = ratio_of(V, s, 20000, 0.5)
                    r40 = ratio_of(V, s, 40000, 0.25)
                    p, h, q, q0 = K.frame_data(V)
                    recs.append(dict(fam=fam, K=Kk, start=tag, ratio_opt=r_opt, ratio_20000=r20, ratio_40000=r40,
                                     resolves=bool(fam == 'relaxed' or np.allclose(V.T @ V.conj(), np.diag(s), atol=1e-10)),
                                     data=dict(p=p.tolist(), h=h.tolist(), t=(q / p).tolist())))
        best = max(recs, key=lambda d: d['ratio_40000'])
        rec = dict(s=list(s), n_runs=len(recs), max_ratio_opt=max(d['ratio_opt'] for d in recs),
                   max_ratio_20000=max(d['ratio_20000'] for d in recs),
                   max_ratio_40000=max(d['ratio_40000'] for d in recs),
                   best=best, runs=[{k: v for k, v in d.items() if k != 'data'} for d in recs],
                   seconds=time.time() - t0)
        out['spectra'].append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k not in ('runs', 'best')}),
              'best', best['fam'], best['K'], best['start'], flush=True)
        json.dump(out, open(os.path.join(HERE, 'adv_part%d.json' % part), 'w'), indent=1, default=float)
    print('done', time.time() - t0, flush=True)


if __name__ == '__main__':
    main()
