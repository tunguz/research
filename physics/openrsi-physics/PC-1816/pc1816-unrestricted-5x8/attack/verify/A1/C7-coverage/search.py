#!/usr/bin/env python3
"""Broader adversarial search for claim C7: max over complete family of the single-input bad-set
measure b, compared with r/s1.  Independent evaluator (badset.bad_measure_exact).

Coverage notes:
 * K=4 base outcomes is WLOG (Caratheodory: for a fixed B the minimal sum of q is an LP over
   probability measures on directions with 4 moment constraints -> optimal measure with <=4 atoms,
   and merging/enlarging only grows B).  K=3 and K=6 are run as cross-checks.
 * Spectra: s3/s1 in {0.01,1/26,1/13,0.15,0.3,0.6} x s2 in {s3, 0.3, 1.0} (s2>=s3), s1=1.
 * Per spectrum: differential evolution (K=4) on the exact-in-z measure, plus random-start and
   seeded Nelder-Mead runs (K=3,4,6); best re-evaluated with npsi=16384 and a 400k grid.
Usage: python search.py [tag]   (writes results/search_<tag>.json, checkpointed per spectrum)
"""
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import differential_evolution, minimize
import badset as bs

HERE = os.path.dirname(os.path.abspath(__file__))


def run_spectrum(s, rng, de_iter=150, n_local=6, maxfev=1500):
    r = s[2]
    target = r / s[0]
    rec = dict(s=list(map(float, s)), r_over_s1=float(target))
    best = (-1.0, None, None)
    runs = []

    def f(x, K, npsi=512):
        a, q = bs.config_from_x(x, K, s)
        return -bs.bad_measure_exact(a, q, npsi)

    # 1. differential evolution, K = 4
    K = 4
    bounds = [(-2.5, 2.5)] * (4 * K) + [(-10, 10)] * K
    t0 = time.time()
    de = differential_evolution(f, bounds, args=(K,), maxiter=de_iter, popsize=10, tol=1e-10,
                                seed=int(rng.integers(1 << 30)), polish=False, init='sobol')
    b = -f(de.x, K, 8192)
    runs.append(dict(method='DE', K=K, b=b, ratio=b / target, nfev=int(de.nfev), sec=time.time() - t0))
    if b > best[0]:
        best = (b, de.x.copy(), K)
    # 2. local Nelder-Mead from random and seeded starts, K in (3,4,6)
    for K in (3, 4, 6):
        for i in range(n_local):
            if i % 2 == 0:
                x0 = rng.normal(size=5 * K) * rng.uniform(0.5, 2.0)
                tag = 'random'
            else:   # near the extremal (+z with all q, -z) configuration, perturbed
                Zr = np.zeros((K, 2)); Zr[0, 0] = Zr[1, 1] = 1.0
                tt = np.full(K, -6.0); tt[0] = 6.0
                x0 = np.concatenate([Zr.ravel(), np.zeros(2 * K), tt]) + rng.uniform(0.05, 0.6) * rng.normal(size=5 * K)
                tag = 'seeded'
            o = minimize(f, x0, args=(K,), method='Nelder-Mead',
                         options=dict(maxfev=maxfev, xatol=1e-7, fatol=1e-9, adaptive=True))
            o2 = minimize(f, o.x, args=(K, 2048), method='Powell', options=dict(maxfev=maxfev, xtol=1e-7, ftol=1e-10))
            b = -f(o2.x, K, 8192)
            runs.append(dict(method='NM+Powell', K=K, start=tag, b=b, ratio=b / target))
            if b > best[0]:
                best = (b, o2.x.copy(), K)
    bbest, xbest, Kbest = best
    a, q = bs.config_from_x(xbest, Kbest, s)
    assert bs.check_config(a, q, s)
    G = bs.hemisphere_grid(400000)
    rec.update(best_b_exact16k=bs.bad_measure_exact(a, q, 16384), best_b_grid400k=bs.bad_measure_grid(a, q, G),
               best_ratio=bs.bad_measure_exact(a, q, 16384) / target, best_K=Kbest,
               best_a=a.tolist(), best_q=q.tolist(),
               max_ratio_random_starts=max([d['ratio'] for d in runs if d.get('start') == 'random'] + [0]),
               recovery_rate_random=float(np.mean([d['ratio'] > 0.99 for d in runs if d.get('start') == 'random'])),
               recovery_rate_seeded=float(np.mean([d['ratio'] > 0.99 for d in runs if d.get('start') == 'seeded'])),
               de_ratio=runs[0]['ratio'], n_runs=len(runs), runs=runs)
    return rec


def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else 'main'
    out_path = os.path.join(HERE, 'results', 'search_%s.json' % tag)
    rng = np.random.default_rng(20261206)
    spectra = []
    for t in (0.01, 1 / 26, 1 / 13, 0.15, 0.3, 0.6):
        for s2 in (t, 0.3, 1.0):
            if s2 >= t - 1e-12:
                spectra.append(np.array([1.0, s2, t]))
    out = dict(spectra=[], started=time.ctime())
    t0 = time.time()
    for s in spectra:
        rec = run_spectrum(s, rng)
        out['spectra'].append(rec)
        out['seconds'] = time.time() - t0
        json.dump(out, open(out_path, 'w'), indent=1, default=float)
        print('s=%s  r/s1=%.4f  best_ratio=%.5f (K=%d)  grid400k_ratio=%.5f  DE=%.4f  maxRandom=%.4f  recov(rand)=%.2f  t=%.0fs'
              % (np.round(s, 4).tolist(), rec['r_over_s1'], rec['best_ratio'], rec['best_K'],
                 rec['best_b_grid400k'] / rec['r_over_s1'], rec['de_ratio'], rec['max_ratio_random_starts'],
                 rec['recovery_rate_random'], time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
