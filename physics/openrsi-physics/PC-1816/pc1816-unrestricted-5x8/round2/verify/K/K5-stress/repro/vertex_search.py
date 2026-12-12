#!/usr/bin/env python3
"""Track K: how loose is the proven T5 per-input bound away from s1 = s2?  (NUMERICAL / CONJECTURE)

Rule pdF (threshold 1 - a(n), whole sphere).  At spectra with Delta = s1 - s2 > 0 (including the
proven vertex Delta = s3 = 2/(4k-1)), maximise the bad-set measure over the structured family with more
restarts and seeds than test_bounds.py, re-evaluate exactly (meridian integration), and compare with
  * the band family h = +-z, t_1 = lam s3/s1, t_2 = (1-lam) s3/s2 (closed-form zone), lam in [0,1];
  * the proven bound (s1-s2+s3) T/(s1 (2 s1+s3)).
If the band value were the true supremum (CONJECTURE), the union bound would give the region
  k * band(s) >= 1; its minimum s3/s1 together with (i) is reported for k = 4, 5, 6.
Writes results/vertex_search.json.
"""
import json
import os
import time

import numpy as np
from scipy.optimize import minimize

import core as C

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'vertex_search.json')


def band_measure(s, lam):
    s1, s2, s3, S, Dl, T = C.spec(s)
    t1, t2 = lam * s3 / s1, (1 - lam) * s3 / s2
    zhi = ((S + 2 * s3) * (1 + t1) / T - 1) / (1 + Dl * (1 + t1) / T)
    zlo = -((S + 2 * s3) * (1 + t2) / T - 1) / (1 - Dl * (1 + t2) / T)
    zhi, zlo = min(zhi, 1.0), max(zlo, -1.0)
    return max(0.0, (zhi - zlo) / 2)


def band_max(s, n=2001):
    lams = np.linspace(0, 1, n)
    vals = [band_measure(s, l) for l in lams]
    i = int(np.argmax(vals))
    return vals[i], float(lams[i])


def band_frame(s, lam):
    s1, s2, s3 = s
    return C.frame_from_data([(s1, [0, 0, 1], lam * s3), (s2, [0, 0, -1], (1 - lam) * s3)], s)


def smooth_bad(V, grid, s, tau):
    m = C.margin(V, grid, 'pdF', s)
    return float(np.mean(1 / (1 + np.exp(np.clip(m / tau, -50, 50)))))


def seed(K, kind, rng):
    if kind == 'band':
        Z = np.zeros((K, 2)); Z[0, 0] = Z[1, 1] = 1.0
        t = np.full(K, -5.0); t[1] = 5.0
        return np.concatenate([Z.ravel(), np.zeros(2 * K), t]) + 0.3 * rng.normal(size=5 * K)
    if kind == 'equatorial':                    # near-horizontal Bloch vectors
        ang = 2 * np.pi * np.arange(K) / K
        Z = np.stack([np.ones(K), np.cos(ang)], axis=1)
        Zi = np.stack([np.zeros(K), np.sin(ang)], axis=1)
        return np.concatenate([Z.ravel(), Zi.ravel(), np.zeros(K)]) + 0.2 * rng.normal(size=5 * K)
    return rng.normal(size=5 * K)


def conj_vertex(k):
    """min y = s3/s1 over (i) Delta < y and k*band_max(s) >= 1 (s1 = 1), scanning Delta and y."""
    best = None
    for Dl in np.linspace(0, 0.3, 301):
        lo, hi = max(Dl, 1e-6), 1.0
        if k * band_max(np.array([1.0, 1 - Dl, hi]), 401)[0] < 1:
            continue
        if Dl > 0 and k * band_max(np.array([1.0, 1 - Dl, lo]), 401)[0] >= 1:
            y = lo
        else:
            for _ in range(50):
                mid = (lo + hi) / 2
                if k * band_max(np.array([1.0, 1 - Dl, mid]), 401)[0] >= 1:
                    hi = mid
                else:
                    lo = mid
            y = hi
        if y >= Dl and 1 - Dl >= y and (best is None or y < best[0]):
            best = (y, Dl)
    return best


def main():
    import sys
    t0 = time.time()
    if len(sys.argv) > 1 and sys.argv[1] == 'conj-only':
        # keep the per-spectrum records already written, recompute only the conjectural vertex
        out = json.load(open(OUT)) if os.path.exists(OUT) else dict(spectra=[])
        out['note'] = 'spectra list may be partial (run interrupted at the wall-time cap); conjectural vertex recomputed'
        out['conjectural_vertex'] = {}
        for k in (4, 5, 6):
            v = conj_vertex(k)
            out['conjectural_vertex'][str(k)] = dict(min_s3_over_s1=v[0], at_Delta=v[1], proven=2 / (4 * k - 1))
            print('k', k, 'conjectural min s3/s1', v, 'proven', 2 / (4 * k - 1), flush=True)
        out['seconds_conj'] = time.time() - t0
        json.dump(out, open(OUT, 'w'), indent=1)
        return
    rng = np.random.default_rng(7)
    Gc = C.sphere_grid(8000, False, rotate=0.7)
    Gf = C.sphere_grid(400000, False)
    spectra = [[1.0, 1 - 2 / 19, 2 / 19], [1.0, 1 - 2 / 15, 2 / 15], [1.0, 0.95, 0.08], [1.0, 0.99, 0.05]]
    out = dict(spectra=[])
    for s_raw in spectra:
        s = np.array(s_raw)
        bd = C.bound('pdF', s)
        bmax, blam = band_max(s)
        cands = []
        for K in (2, 3, 4, 6):
            for kind in ('random', 'random', 'random', 'band', 'equatorial'):
                x0 = seed(K, kind, rng)
                for tau in (2e-2, 5e-3, 1e-3):
                    o = minimize(lambda x: -smooth_bad(C.structured_frame(x, K, s), Gc, s, tau), x0,
                                 method='Powell', options=dict(maxiter=2500, xtol=1e-6, ftol=1e-9))
                    x0 = o.x
                V = C.structured_frame(x0, K, s)
                cands.append((C.bad_measure(V, Gf, 'pdF', s), V, 'K=%d %s' % (K, kind)))
        cands.sort(key=lambda z: -z[0])
        ex = [(C.exact_measure(V, 'pdF', s, 6000), d) for _, V, d in cands[:4]]
        bf = C.exact_measure(band_frame(s, blam), 'pdF', s, 6000)
        best = max(ex, key=lambda z: z[0])
        rec = dict(s=list(s), bound=bd, band_max=bmax, band_lambda=blam, band_frame_exact=bf,
                   band_over_bound=bmax / bd, best_optimised_exact=best[0], best_from=best[1],
                   best_over_band=best[0] / bmax, best_over_bound=best[0] / bd, runs=len(cands))
        print(json.dumps(rec), flush=True)
        out['spectra'].append(rec)
        json.dump(out, open(OUT, 'w'), indent=1)
    out['conjectural_vertex'] = {}
    for k in (4, 5, 6):
        v = conj_vertex(k)
        out['conjectural_vertex'][str(k)] = dict(min_s3_over_s1=v[0], at_Delta=v[1], proven=2 / (4 * k - 1))
        print('k', k, 'conjectural min s3/s1', v, 'proven', 2 / (4 * k - 1), flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
