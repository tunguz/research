#!/usr/bin/env python3
"""Targeted smoothed random-start search (as search2.py mode B, K in {3,4,6}) in the regime relevant
to the improved constant: s3/s1 in {1/26, 0.06, 1/13} x s2 in {s3, 0.1, 0.5, 0.8, 1.0}.
Usage: python search3.py PART(0|1) nstarts   -> results/search3_partP.json"""
import json, os, sys, time
import numpy as np
from scipy.optimize import minimize
import badset as bs
from search2 import smooth
H = os.path.dirname(os.path.abspath(__file__))
part, nst = int(sys.argv[1]), int(sys.argv[2])
spectra = [[1.0, s2 if s2 is not None else t, t] for t in (1/26, 0.06, 1/13) for s2 in (None, 0.1, 0.5, 0.8, 1.0)]
spectra = spectra[part::2]
G = bs.hemisphere_grid(6000, rotate=0.83)
rng = np.random.default_rng(1000 + part)
out = []; t0 = time.time()
for s in spectra:
    s = np.array(s); tgt = s[2] / s[0]; res = []
    for i in range(nst):
        K = (3, 4, 6)[i % 3]
        x = rng.normal(size=5 * K) * rng.uniform(0.5, 2.0)
        for tau in (0.05, 0.01, 0.002):
            x = minimize(smooth, x, args=(K, s, G, tau, 'B'), method='Powell', options=dict(maxfev=3000, xtol=1e-6, ftol=1e-9)).x
        a, q = bs.config_from_x(x, K, s)
        res.append(bs.bad_measure_exact(a, q, 8192) / tgt)
    rec = dict(s=s.tolist(), n=nst, best_ratio=max(res), frac_ge_099=float(np.mean(np.array(res) > 0.99)), ratios=res)
    out.append(rec); json.dump(out, open(os.path.join(H, 'results', 'search3_part%d.json' % part), 'w'), indent=1)
    print('s=', np.round(s, 4).tolist(), 'best=%.7f' % rec['best_ratio'], 'frac>=0.99=%.2f' % rec['frac_ge_099'], 't=%.0f' % (time.time() - t0), flush=True)
