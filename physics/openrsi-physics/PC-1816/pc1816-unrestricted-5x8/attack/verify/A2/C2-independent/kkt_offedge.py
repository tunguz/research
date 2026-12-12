#!/usr/bin/env python3
"""Step 4: first-order (KKT) check and off-edge test at the track's reported minimizers,
with this folder's independent objective/Jacobian.
For each core: decode track z_best -> (V, s2, s3); compute grad F = 2 J^T r w.r.t. (V, s2, s3);
report dF/ds3 (positive = moving into the region raises F, i.e. the 2m edge is locally active),
|grad_V| and dF/ds2.  Then (optional, argv[1] == 'polish') re-minimize over V (warm start, TRF)
at fixed (s2, s3*(1+d)) for d in {0, 0.02, 0.1} to see whether F rises off the edge."""
import json
import os
import sys

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent')
from myreal import Core, decode_track_z

TABLE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores/core_table.json'
OUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results/kkt_offedge.json'

if __name__ == '__main__':
    polish = len(sys.argv) > 1 and sys.argv[1] == 'polish'
    rows = json.load(open(TABLE))['cores']
    out = []
    for r in rows:
        c = Core(r['edges'], r['m'])
        V, s2, s3 = decode_track_z(c, r['z_best'], r['m'])
        res = c.res_V(V, s2, s3)
        J, Js = c.jac_V(V, s2, s3)
        F = float(res @ res)
        gV = 2 * J.T @ res
        gs = 2 * Js.T @ res
        o = {'source': r['source'], 'index': r['index'], 'F': F, 's2': s2, 's3_over_h': s3 / c.h,
             'dF_ds2': float(gs[0]), 'dF_ds3': float(gs[1]), 'norm_grad_V': float(np.linalg.norm(gV)),
             'rel_dF_ds3': float(gs[1] * s3 / max(F, 1e-300)),   # logarithmic slope d ln F / d ln s3
             'track_active': r['active_at_minimizer']}
        if polish:
            prof = {}
            for d in (0.0, 0.02, 0.1):
                Fp, _, _ = c.solve_fixed(s2, s3 * (1 + d), V0=V, max_nfev=3000)
                prof[str(d)] = Fp
            o['offedge_warm'] = prof
        out.append(o)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, 'w'), indent=1)
    import collections
    pos = [o for o in out if o['dF_ds3'] > 0]
    print('cores with dF/ds3 > 0 at track point:', len(pos), 'of', len(out))
    neg = [(o['source'], o['index'], o['dF_ds3'], o['rel_dF_ds3'], o['s3_over_h'], o['track_active']) for o in out if o['dF_ds3'] <= 0]
    print('dF/ds3 <= 0:', neg)
    ls = np.array([o['rel_dF_ds3'] for o in out if 'triangle' not in o['track_active'] or '2m' in o['track_active']])
    print('log-slope d lnF/d ln s3 at track points (2m-active): min %.2f median %.2f max %.2f' % (ls.min(), np.median(ls), ls.max()))
    print('max |grad_V| / sqrt(F):', max(o['norm_grad_V'] / np.sqrt(max(o['F'], 1e-300)) for o in out))
    if polish:
        bad = [(o['source'], o['index'], o['offedge_warm']) for o in out
               if not (o['offedge_warm']['0.1'] > o['offedge_warm']['0.02'] > o['offedge_warm']['0.0'] * (1 - 1e-9))]
        print('cores where warm-started fixed-state F does not increase off the edge:', bad)
