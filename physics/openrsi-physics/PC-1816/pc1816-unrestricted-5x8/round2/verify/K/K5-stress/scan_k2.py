#!/usr/bin/env python3
"""K5 stress test: the complete two-outcome family (K=2) over a map of admissible spectra (NUMERICAL).

Every K=2 frame is, up to a rotation about z and phases, given by a 2x2 rotation angle a (a=0: band; a=pi/4:
the 'V-shape' that wins outside (i)) and a q split lam.  For each spectrum (s1=1, s3=y, Delta=s1-s2 <= y,
i.e. inside condition (i) up to its boundary) maximise the pdF bad-set measure over (a, lam) on a 30k grid,
refine the best (a, lam) locally, re-evaluate exactly (z-slices) and compare with the band value.
Also tests whether any K=2 frame reaches 1/k at spectra below the conjectural vertex (k=4,5,6).
Writes results/scan_k2.json."""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import measure as M  # noqa: E402


def k2_data(s, a, lam):
    c, sn = np.cos(a), np.sin(a)
    p = np.array([s[0] * c * c + s[1] * sn * sn, s[0] * sn * sn + s[1] * c * c])
    x = 2 * np.sqrt(s[0] * s[1]) * c * sn
    P = np.array([[x, 0, s[0] * c * c - s[1] * sn * sn], [-x, 0, s[0] * sn * sn - s[1] * c * c]])
    q = np.array([lam, 1 - lam]) * s[2]
    return p, P, q


def k2_max(s, G, th):
    A = np.linspace(0, np.pi / 2, 61)
    L = np.linspace(0, 1, 26)
    best = (-1.0, 0.0, 0.0)
    for a in A:
        for lam in L:
            p, P, q = k2_data(s, a, lam)
            r = (p[None, :] + G @ P.T) / (2 * (p + q)[None, :])
            v = float(np.mean(r.max(axis=1) <= th))
            if v > best[0]:
                best = (v, a, lam)
    # local refinement with a smooth surrogate around the best grid point
    def f(z):
        p, P, q = k2_data(s, z[0], min(max(z[1], 0.0), 1.0))
        r = (p[None, :] + G @ P.T) / (2 * (p + q)[None, :])
        m = r.max(axis=1) - th
        return -float(np.mean(1 / (1 + np.exp(np.clip(m / 2e-3, -60, 60)))))
    o = minimize(f, [best[1], best[2]], method='Nelder-Mead', options=dict(xatol=1e-6, fatol=1e-9, maxiter=400))
    a, lam = o.x[0], min(max(o.x[1], 0.0), 1.0)
    cands = [(best[1], best[2]), (a, lam), (0.0, 0.0)]
    ex = [(M.exact_measure(*k2_data(s, aa, ll), s, Nz=6000, refine=100), aa, ll) for aa, ll in cands]
    return max(ex, key=lambda z: z[0])


def main():
    t0 = time.time()
    G = M.fib_grid(30000, rotate=0.123)
    out = dict(points=[])
    ys = [0.06, 0.08, 0.10, 2 / 19, 0.12, 2 / 15, 0.15, (2 / 3) * (np.sqrt(39) - 6), 0.18, 0.2, 0.25]
    for y in ys:
        for frac in (0.0, 0.25, 0.5, 0.75, 0.9, 1.0):
            Dl = frac * y
            s = np.array([1.0, 1.0 - Dl, y])
            th = M.theta(s, G[:, 2])
            v, a, lam = k2_max(s, G, th)
            band = M.band_value(s)
            rec = dict(s=list(s), Delta_over_s3=frac, k2_best_exact=v, a=float(a), lam=float(lam), band=band,
                       bound=M.pdF_bound(s), best_over_band=v / band if band > 0 else None)
            out['points'].append(rec)
            print('y=%.4f D/y=%.2f  K2best=%.6f (a=%.3f lam=%.2f) band=%.6f bound=%.6f  best/band=%.5f  %.0fs' % (
                y, frac, v, a, lam, band, rec['bound'], rec['best_over_band'], time.time() - t0), flush=True)
            json.dump(out, open(os.path.join(HERE, 'results', 'scan_k2.json'), 'w'), indent=1)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'results', 'scan_k2.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
