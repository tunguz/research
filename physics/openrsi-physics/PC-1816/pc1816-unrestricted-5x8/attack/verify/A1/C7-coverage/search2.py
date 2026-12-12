#!/usr/bin/env python3
"""Random-start search with a SMOOTHED objective (gives signal where B is empty), then exact polish.
Objective: mean over a 6000-pt hemisphere grid of sigmoid(-m/tau), m = max_k (n.a_k - q_k)/(|a_k|+q_k)
(the track's normalisation: overlap - 1/2 up to a factor 2), tau annealed 0.05 -> 0.01 -> 0.002.
Mode 'B' = true bad set; mode 'R' = relaxed set {sum_k (n.a_k)^+ <= r} (positive control).
Usage: python search2.py MODE tag nstarts
"""
import json, os, sys, time
import numpy as np
from scipy.optimize import minimize
import badset as bs
HERE = os.path.dirname(os.path.abspath(__file__))


def smooth(x, K, s, G, tau, mode):
    a, q = bs.config_from_x(x, K, s)
    P = G @ a.T
    if mode == 'B':
        m = ((P - q[None, :]) / (np.linalg.norm(a, axis=1) + q)[None, :]).max(axis=1)
    else:
        m = (np.clip(P, 0, None).sum(axis=1) - s[2]) / (s[0] + s[1])
    return -float(np.mean(1.0 / (1.0 + np.exp(np.clip(m / tau, -50, 50)))))


def main():
    mode, tag, nst = sys.argv[1], sys.argv[2], int(sys.argv[3])
    G = bs.hemisphere_grid(6000, rotate=0.41)
    Gf = bs.hemisphere_grid(400000)
    rng = np.random.default_rng(99 if mode == 'B' else 98)
    if mode == 'B':
        spectra = [[1, 1, 1/13], [1, 0.3, 1/13], [1, 1/13, 1/13], [1, 1, 0.3], [1, 0.3, 0.3], [1, 0.6, 0.6], [1, 1, 0.02], [1, 0.05, 0.05]]
    else:
        spectra = [[1, 1, 0.05], [1, 0.6, 0.05], [1, 0.05, 0.05]]
    out = dict(mode=mode, spectra=[])
    t0 = time.time()
    for s in spectra:
        s = np.array(s, float); target = s[2] / s[0]
        res = []
        for i in range(nst):
            K = (3, 4, 6)[i % 3]
            if i % 4 == 3 and mode == 'R':   # seeded near the vertical configuration
                Zr = np.zeros((K, 2)); Zr[0, 0] = Zr[1, 1] = 1.0; tt = np.full(K, -6.0); tt[0] = 6.0
                x = np.concatenate([Zr.ravel(), np.zeros(2 * K), tt]) + 0.3 * rng.normal(size=5 * K); st = 'seeded'
            else:
                x = rng.normal(size=5 * K) * rng.uniform(0.5, 2.0); st = 'random'
            for tau in (0.05, 0.01, 0.002):
                o = minimize(smooth, x, args=(K, s, G, tau, mode), method='Powell', options=dict(maxfev=3000, xtol=1e-6, ftol=1e-9))
                x = o.x
            a, q = bs.config_from_x(x, K, s)
            if mode == 'B':
                b = bs.bad_measure_exact(a, q, 8192)
            else:
                b = bs.relaxed_measure_grid(a, q, Gf, s[2])
            res.append(dict(K=K, start=st, ratio=b / target, a=a.tolist(), q=q.tolist()))
        best = max(res, key=lambda d: d['ratio'])
        rec = dict(s=s.tolist(), r_over_s1=target, n=len(res), best_ratio=best['ratio'], best=best,
                   ratios=[d['ratio'] for d in res], frac_ge_099=float(np.mean([d['ratio'] > 0.99 for d in res])))
        out['spectra'].append(rec); out['seconds'] = time.time() - t0
        json.dump(out, open(os.path.join(HERE, 'results', 'search2_%s_%s.json' % (mode, tag)), 'w'), indent=1, default=float)
        print(mode, 's=', np.round(s, 4).tolist(), 'best_ratio=%.5f' % best['ratio'], 'frac>=0.99: %.2f' % rec['frac_ge_099'],
              'ratios:', np.round(rec['ratios'], 3).tolist(), 't=%.0f' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
