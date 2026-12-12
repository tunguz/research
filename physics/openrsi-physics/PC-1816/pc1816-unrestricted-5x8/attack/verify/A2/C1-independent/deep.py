#!/usr/bin/env python3
"""Deeper independent runs on the weakest cores (smallest reported minima).

(a) NSTART TRF starts with the state pinned to the 2m edge (c = 0, s2 free), own seeds,
    then the best 3 continued for POLISH evaluations;
(b) NFIX fixed-state LM runs (unitaries only, exact Cayley parametrization) at the track's
    reported best state.
usage: python deep.py OUT.json NSTART NFEV POLISH NFIX src:idx [src:idx ...]
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C1-independent')
from indep import ROOT, Core, haar, load_cores  # noqa: E402


def main():
    out, NSTART, NFEV, POLISH, NFIX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    keys = sys.argv[6:]
    cores = {f"{c['source']}:{c['index']}": c for c in load_cores()}
    table = {r['source'] + ':' + str(r['index']): r
             for r in json.load(open(f'{ROOT}/attack/state/cores/core_table.json'))['cores']}
    try:
        results = json.load(open(out))
    except Exception:
        results = {}
    for key in keys:
        if key in results:
            continue
        t0 = time.time()
        c = cores[key]
        co = Core(c['edges'], c['m'])
        lb = np.concatenate([np.full(9 * co.P, -np.inf), [0.0, 0.0]])
        ub = np.concatenate([np.full(9 * co.P, np.inf), [1e-13, 1.0]])
        runs = []
        for k in range(NSTART):
            rng = np.random.default_rng(5_300_000 + 1000 * c['index'] + 97 * (c['source'] == '4x11') + k)
            W = np.array([haar(rng) for _ in range(co.P)])
            z0 = np.concatenate([rng.normal(scale=0.05, size=9 * co.P), [0.0, rng.uniform()]])
            res = least_squares(co.fun, z0, jac=co.jac, args=(W,), method='trf', bounds=(lb, ub),
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=NFEV)
            runs.append((co.cost_at(res.x, W), res.x, W))
        runs.sort(key=lambda r: r[0])
        pol = []
        for cost, z, W in runs[:3]:
            res = least_squares(co.fun, z, jac=co.jac, args=(W,), method='trf', bounds=(lb, ub),
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=POLISH)
            pc = co.cost_at(res.x, W)
            pol.append((min(pc, cost), co.describe(res.x if pc < cost else z, W)))
        pol.sort(key=lambda r: r[0])
        tr = table[key]
        s2t, s3t = tr['amplitudes_s1_1'][1], tr['amplitudes_s1_1'][2]
        g = np.array([1.0, s2t ** 2, s3t ** 2])
        fixed = sorted(co.solve_fixed(g, 6_600_000 + k, max_nfev=4000)[0] for k in range(NFIX))
        results[key] = {'track_min': tr['min_residual2_over_region'], 'track_state': [1.0, s2t, s3t],
                        'edge_pinned_starts': [r[0] for r in runs], 'edge_pinned_polished_best': pol[0][0],
                        'edge_pinned_polished_state': pol[0][1],
                        'fixed_state_LM_at_track_state': fixed, 'seconds': time.time() - t0}
        json.dump(results, open(out, 'w'), indent=1)
        print(key, 'track %.3e | edge-pinned best start %.3e polished %.3e (s2 %.5f) | fixed-state LM best %.3e (n<1e-20: %d) | %.0fs'
              % (tr['min_residual2_over_region'], runs[0][0], pol[0][0], pol[0][1]['s2'], fixed[0],
                 sum(f < 1e-20 for f in fixed), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
