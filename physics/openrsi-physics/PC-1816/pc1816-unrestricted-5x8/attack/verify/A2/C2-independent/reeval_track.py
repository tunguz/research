#!/usr/bin/env python3
"""Step 1: re-evaluate every track minimizer (core_table.json z_best) with the independent
objective of myreal.py, and recompute g2/g3, the archived-box test and active constraints
from the decoded state.  Read-only use of the track's table."""
import json
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent')
from myreal import Core, decode_track_z

TABLE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores/core_table.json'
OUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/reeval_track.json'

if __name__ == '__main__':
    rows = json.load(open(TABLE))['cores']
    out = []
    E5 = np.exp(5.0)
    for r in rows:
        c = Core(r['edges'], r['m'])
        V, s2, s3 = decode_track_z(c, r['z_best'], r['m'])
        F = c.F(V, s2, s3)
        g = np.array([1.0, s2 * s2, s3 * s3])
        gs = np.sort(g)[::-1]
        in_box = (gs[0] / gs[1] <= E5) and (gs[1] / gs[2] <= E5)
        # edge-only residual after exact polar re-orthonormalization
        Fe = 0.0
        U = []
        for x in range(c.P):
            M = V[3 * x:3 * x + 3].T
            W_, _, Vh = np.linalg.svd(M)
            U.append(W_ @ Vh)
        Vp = np.concatenate([u.T for u in U])
        Fp = c.F(Vp, s2, s3)
        out.append({'source': r['source'], 'index': r['index'], 'm': r['m'],
                    'track_min': r['min_residual2_over_region'], 'my_F_at_track_point': F,
                    'rel_diff': abs(F - r['min_residual2_over_region']) / max(r['min_residual2_over_region'], 1e-300),
                    'F_after_polar': Fp,
                    's2': s2, 's3': s3, 'track_s': r['amplitudes_s1_1'],
                    'g2/g3': float(gs[1] / gs[2]), 'g1/g2': float(gs[0] / gs[1]), 'in_archived_box': bool(in_box),
                    'active_mine': c.active((1.0, s2, s3)), 'active_track': r['active_at_minimizer'],
                    's3_over_h': s3 / c.h})
    json.dump(out, open(OUT, 'w'), indent=1)
    rd = np.array([o['rel_diff'] for o in out])
    print('max rel diff between my F at track point and track min:', rd.max(), 'median', np.median(rd))
    bad = [(o['source'], o['index'], o['track_min'], o['my_F_at_track_point']) for o in out if o['rel_diff'] > 1e-3]
    print('cores with rel diff > 1e-3:', bad)
    print('g2/g3 range', min(o['g2/g3'] for o in out), max(o['g2/g3'] for o in out))
    print('any in archived box:', any(o['in_archived_box'] for o in out))
    from collections import Counter
    print(Counter((o['source'], tuple(o['active_mine'])) for o in out))
    mism = [(o['source'], o['index'], o['active_mine'], o['active_track']) for o in out if set(o['active_mine']) != set(o['active_track'])]
    print('active mismatches:', mism)
    print('F after polar re-orthonormalization / F, max ratio:', max(o['F_after_polar'] / max(o['my_F_at_track_point'], 1e-300) for o in out))
