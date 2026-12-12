#!/usr/bin/env python3
"""Run A: per-core minimum along the 2m edge (s3 = 1/(2m)) with own code.
Grid of fixed states s2 in {1-h, 0.975, 0.985, 0.995, 1} (h = 1/(2m)), STARTS TRF starts each,
then bounded Brent refinement over s2 in [1-h, 1] with warm-started inner TRF solves.
Usage: python run_group.py SRC(P4B11|B8) core[,core..] STARTS OUT.json
"""
import json, os, sys, time
import numpy as np
from scipy.optimize import minimize_scalar
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from myfit import FixedStateCore

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../..'))
SRC = {'P4B11': (os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json'), 15),
       'B8': (os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json'), 13)}

if __name__ == '__main__':
    tag, ks, starts, outf = sys.argv[1], [int(k) for k in sys.argv[2].split(',')], int(sys.argv[3]), sys.argv[4]
    path, m = SRC[tag]
    h = 1.0 / (2 * m)
    cores = json.load(open(path))['cores']
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    for k in ks:
        if str(k) in out:
            continue
        c = FixedStateCore(cores[k])
        grid = {}
        best = (np.inf, None, None)
        for s2 in (1 - h, 0.975, 0.985, 0.995, 1.0):
            g = np.array([1.0, s2 * s2, h * h])
            vals = []
            for s in range(starts):
                v, x = c.solve_fixed(g, 900000 + 1000 * k + s)
                vals.append(v)
                if v < best[0]:
                    best = (v, s2, x)
            grid[f'{s2:.6f}'] = {'min': min(vals), 'median': float(np.median(vals))}
        xb = best[2]
        def f(s2):
            v, _ = c.solve_fixed(np.array([1.0, s2 * s2, h * h]), 0, x0=xb)
            return v
        r = minimize_scalar(f, bounds=(1 - h, 1.0), method='bounded', options={'xatol': 1e-7})
        ref = {'s2': float(r.x), 'min': float(r.fun)}
        out[str(k)] = {'m': m, 'h': h, 'starts_per_state': starts, 'grid': grid,
                       'grid_best': {'s2': best[1], 'min': best[0]}, 'brent_refined': ref,
                       'min_over_edge_found': min(best[0], ref['min'])}
        json.dump(out, open(outf, 'w'), indent=1)
        print(f'[{time.time()-t0:6.0f}s] {tag} core {k}: grid best {best[0]:.10e} at s2={best[1]:.6f}; '
              f'brent {ref["min"]:.10e} at s2={ref["s2"]:.7f}', flush=True)
