#!/usr/bin/env python3
"""K4-stress step 1: cross-validate the track's measure code against the independent evaluator.

(a) positive controls: E (symH: exactly s3/s1; asymH: tau = s3 (S+s1+2 s3)/(s1 T) ...) and E' at s1=s2,
    two-outcome frames at s1 = s2 (asymF bad set = zone of measure exactly s3/s1).
(b) random frames (structured + random POVMs, wide spectra incl. regimes not sampled by the track:
    large s3, small s2, s3 ~ s2, s3 = 0): indep quad vs indep midpoint vs track exact_measure vs MC.
Writes results/crosscheck.json.  NUMERICAL.
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import core as C          # the track's code (byte-identical copy)
import indep as I


def main():
    rng = np.random.default_rng(4242)
    out = dict(controls=[], random=[])
    # (a) controls
    for s in ([1, 1, 0.05], [1, 0.7, 0.05], [1, 0.02, 0.002], [1, 0.3, 0.3], [1, 1, 1], [1, 0.5, 0.0]):
        s = np.array(s, dtype=float)
        s1, s2, s3, S, Dl, T = I.sp(s)
        E = I.frame_E(s)
        assert I.resolves(E, s)
        mq, _ = I.measure_quad(E, 'symH', s)
        tau = s3 * (S + s1 + 2 * s3) / (s1 * T)
        rec = dict(s=list(s), E_symH_quad=mq, E_symH_exact=min(s3 / s1, 1.0),
                   E_asymH_quad=I.measure_quad(E, 'asymH', s)[0], E_asymH_formula=min(tau, 1.0),
                   E_asymH_ratio=I.measure_quad(E, 'asymH', s)[0] / I.bound('asymH', s) if s3 > 0 else None)
        if s1 == s2:
            Ep = I.frame_Ep(s)
            rec['Ep_asymF_quad'] = I.measure_quad(Ep, 'asymF', s)[0]
            rec['Ep_asymF_bound'] = I.bound('asymF', s)
        out['controls'].append(rec)
        print('control', rec, flush=True)
    # two-outcome frames at s1=s2 (should all attain the asymF bound exactly when tau's in [-1,1])
    for it in range(6):
        s3 = rng.uniform(0.02, 0.3)
        s = np.array([1.0, 1.0, s3])
        h = rng.normal(size=3); h /= np.linalg.norm(h)
        q1 = rng.uniform(0, s3)
        V = C.frame_from_data([(1.0, h, q1), (1.0, -h, s3 - q1)], s)
        mq, e = I.measure_quad(V, 'asymF', s)
        rec = dict(s=list(s), q1=q1, quad=mq, quad_err=e, bound=I.bound('asymF', s),
                   track_exact_4000=C.exact_measure(V, 'asymF', s, 4000))
        out['controls'].append(rec)
        print('twoout', rec, flush=True)
    # (b) random frames
    t0 = time.time()
    worst = 0.0
    for it in range(120):
        u = rng.random()
        if u < 0.2:
            s = np.array([1.0, 1.0, rng.uniform(0.01, 1.0)])
        elif u < 0.4:
            s2 = rng.uniform(0.0, 0.15); s = np.array([1.0, s2, rng.uniform(0, s2)])
        elif u < 0.6:
            s2 = rng.uniform(0.2, 1.0); s = np.array([1.0, s2, rng.uniform(0.6, 1.0) * s2])
        else:
            s2 = rng.uniform(0.0, 1.0); s = np.array([1.0, s2, rng.uniform(0, 1) * s2])
        K = int(rng.integers(2, 7))
        if rng.random() < 0.6:
            V = I.frame_from_params(rng.normal(size=5 * K), K, s)
        else:
            V = C.filtered_frame(C.random_povm(int(rng.integers(2, 8)), rng), s, 'B')[1]
        assert I.resolves(V, s, 1e-8)
        for r in I.RULES:
            if I.bound(r, s) <= 0:
                continue
            mq, e = I.measure_quad(V, r, s)
            mm = I.measure_mid(V, r, s, 20000)
            tx = C.exact_measure(V, r, s, 2000)
            mc = I.measure_mc(V, r, s, 200000, rng)
            worst = max(worst, abs(mq - tx))
            out['random'].append(dict(s=list(s), K=len(V), rule=r, quad=mq, quad_err=e, mid=mm,
                                      track_exact_2000=tx, mc=mc, bound=I.bound(r, s), ratio=mq / I.bound(r, s)))
    R = out['random']
    out['summary'] = dict(n=len(R), max_abs_quad_minus_track=max(abs(d['quad'] - d['track_exact_2000']) for d in R),
                          max_abs_quad_minus_mid=max(abs(d['quad'] - d['mid']) for d in R),
                          max_abs_quad_minus_mc=max(abs(d['quad'] - d['mc']) for d in R),
                          max_ratio_by_rule={r: max(d['ratio'] for d in R if d['rule'] == r) for r in I.RULES},
                          seconds=time.time() - t0)
    print(out['summary'], flush=True)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'crosscheck.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
