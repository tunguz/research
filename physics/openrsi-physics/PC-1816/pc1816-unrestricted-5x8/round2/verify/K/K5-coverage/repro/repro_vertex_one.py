#!/usr/bin/env python3
"""K5 audit: re-run the track's vertex_search for ONE spectrum (same rng stream, same family, same optimiser).

The rng draws of earlier spectra are replayed (seed() consumes exactly 5K normals per call) so that the
run for spectrum j is bit-for-bit the same computation as in the original sequential run.
Usage: repro_vertex_one.py j   (j = 0..3).  Writes results/repro_spectrum_<j>.json (per-run records).
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

import core as C
import vertex_search as VS

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    j = int(sys.argv[1])
    t0 = time.time()
    rng = np.random.default_rng(7)
    Gc = C.sphere_grid(8000, False, rotate=0.7)
    Gf = C.sphere_grid(400000, False)
    spectra = [[1.0, 1 - 2 / 19, 2 / 19], [1.0, 1 - 2 / 15, 2 / 15], [1.0, 0.95, 0.08], [1.0, 0.99, 0.05]]
    # replay draws of earlier spectra
    for _ in range(j):
        for K in (2, 3, 4, 6):
            for kind in ('random', 'random', 'random', 'band', 'equatorial'):
                VS.seed(K, kind, rng)
    s = np.array(spectra[j])
    bd = C.bound('pdF', s)
    bmax, blam = VS.band_max(s)
    runs = []
    cands = []
    out = dict(s=list(s), bound=bd, band_max=bmax, band_lambda=blam, runs=runs)
    OUT = os.path.join(HERE, 'results', 'repro_spectrum_%d.json' % j)
    for K in (2, 3, 4, 6):
        for kind in ('random', 'random', 'random', 'band', 'equatorial'):
            x0 = VS.seed(K, kind, rng)
            t1 = time.time()
            nfev = 0
            for tau in (2e-2, 5e-3, 1e-3):
                o = minimize(lambda x: -VS.smooth_bad(C.structured_frame(x, K, s), Gc, s, tau), x0,
                             method='Powell', options=dict(maxiter=2500, xtol=1e-6, ftol=1e-9))
                x0 = o.x
                nfev += o.nfev
            V = C.structured_frame(x0, K, s)
            fine = C.bad_measure(V, Gf, 'pdF', s)
            cands.append((fine, V, 'K=%d %s' % (K, kind)))
            runs.append(dict(K=K, kind=kind, fine_grid=fine, fine_over_band=fine / bmax, nfev=nfev,
                             seconds=time.time() - t1, x=list(map(float, x0))))
            print(json.dumps({k: v for k, v in runs[-1].items() if k != 'x'}), flush=True)
            json.dump(out, open(OUT, 'w'), indent=1)
    cands.sort(key=lambda z: -z[0])
    ex = [(C.exact_measure(V, 'pdF', s, 6000), d) for _, V, d in cands[:4]]
    best = max(ex, key=lambda z: z[0])
    out.update(best_optimised_exact=best[0], best_from=best[1], top4_exact=ex,
               best_over_band=best[0] / bmax, best_over_bound=best[0] / bd, seconds=time.time() - t0)
    print('DONE', json.dumps({k: v for k, v in out.items() if k != 'runs'}), flush=True)
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
