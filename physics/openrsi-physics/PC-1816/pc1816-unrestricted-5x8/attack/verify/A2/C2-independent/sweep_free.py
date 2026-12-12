#!/usr/bin/env python3
"""Step 2: independent free-state minimization over the closed region for all 165 cores,
with box-bounded TRF (myreal.Core.solve_free), own random starts (seed = 7919 + core id),
NSTART starts x NFEV1 evaluations, then a polish of the best with NFEV2 evaluations.
Checkpoints after every core.  Usage: python sweep_free.py NSTART NFEV1 NFEV2 [subset]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent')
from myreal import Core

TABLE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores/core_table.json'
OUTD = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results'

if __name__ == '__main__':
    NSTART, NFEV1, NFEV2 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    os.makedirs(OUTD, exist_ok=True)
    out_path = os.path.join(OUTD, 'sweep_free_%d_%d_%d.json' % (NSTART, NFEV1, NFEV2))
    rows = json.load(open(TABLE))['cores']
    done = {}
    if os.path.exists(out_path):
        for o in json.load(open(out_path)):
            done[(o['source'], o['index'])] = o
    res = list(done.values())
    t00 = time.time()
    for cid, r in enumerate(rows):
        key = (r['source'], r['index'])
        if key in done:
            continue
        c = Core(r['edges'], r['m'])
        rng = np.random.default_rng(7919 + cid)
        t0 = time.time()
        starts = []
        nfail = 0
        while len(starts) < NSTART:
            try:
                F, z, s, nfev = c.solve_free(rng, max_nfev=NFEV1)
                starts.append((F, z, s))
            except Exception as e:   # e.g. LinAlgError (SVD did not converge): new random start
                nfail += 1
                if nfail > 20:
                    break
        starts.sort(key=lambda q: q[0])
        F1, z1, s1 = starts[0]
        try:
            F2, z2, s2_, nfev2 = c.solve_free(z0=z1, max_nfev=NFEV2)
        except Exception:
            F2 = np.inf
        if F2 > F1:
            F2, z2, s2_ = F1, z1, s1
        s = [float(v) for v in s2_]
        o = {'source': r['source'], 'index': r['index'], 'm': r['m'], 'P': c.P, 'n_edges': len(r['edges']),
             'my_min': F2, 'my_s': s, 's3_over_h': s[2] / c.h, 'triangle_slack': s[1] + s[2] - 1.0,
             'one_minus_s2': 1.0 - s[1], 'g2/g3': (s[1] / s[2]) ** 2,
             'active_1e-6': c.active(s, 1e-6), 'active_1e-3': c.active(s, 1e-3),
             'start_mins': [float(q[0]) for q in starts],
             'start_s3_over_h': [float(q[2][2] / c.h) for q in starts],
             'track_min': r['min_residual2_over_region'], 'track_s': r['amplitudes_s1_1'],
             'track_active': r['active_at_minimizer'], 'secs': time.time() - t0, 'failed_starts': nfail}
        res.append(o)
        json.dump(res, open(out_path + '.tmp', 'w'), indent=1)
        os.replace(out_path + '.tmp', out_path)
        print('%s %3d P=%d my_min %.3e track %.3e s3/h %.5f tri %.2e 1-s2 %.2e act %s | track %s  %.1fs (tot %.0fs)' % (
            r['source'], r['index'], c.P, F2, r['min_residual2_over_region'], o['s3_over_h'], o['triangle_slack'],
            o['one_minus_s2'], o['active_1e-6'], r['active_at_minimizer'], o['secs'], time.time() - t00), flush=True)
