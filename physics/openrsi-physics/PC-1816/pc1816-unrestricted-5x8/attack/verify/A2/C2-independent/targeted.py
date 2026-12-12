#!/usr/bin/env python3
"""Step 3 (independent code, own seeds, TRF without state bounds at FIXED states):
 (a) 4x11 core 0 profile: min over Alice matrices at s = (1,1,s3) and (1,1-s3,s3) vs 2 s3^6
 (b) 5x8 core 83: fixed-state minima at the triangle/2m corner, the track's reported point,
     along the 2m edge and along the triangle edge; random starts AND warm starts from the
     track's z_best matrices (decoded, read-only) moved to each state.
 (c) monotonicity profiles in s3 for a few more cores (s2 chosen on both region edges).
Writes results/targeted.json incrementally."""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent')
from myreal import Core, decode_track_z

TABLE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores/core_table.json'
OUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results/targeted.json'


def best_fixed(c, s2, s3, rng, nstart, nfev, V0s=()):
    vals = []
    for V0 in V0s:
        vals.append(('warm', c.solve_fixed(s2, s3, V0=V0, max_nfev=nfev)[0]))
    for _ in range(nstart):
        vals.append(('rand', c.solve_fixed(s2, s3, rng=rng, max_nfev=nfev)[0]))
    return vals


def save(res):
    json.dump(res, open(OUT + '.tmp', 'w'), indent=1)
    os.replace(OUT + '.tmp', OUT)


if __name__ == '__main__':
    rows = json.load(open(TABLE))['cores']
    get = lambda src, i: [r for r in rows if r['source'] == src and r['index'] == i][0]
    res = {}
    rng = np.random.default_rng(424242)
    t00 = time.time()
    # (a) 4x11 core 0
    r = get('4x11', 0); c = Core(r['edges'], r['m'])
    prof = []
    for s3 in [0.005, 0.01, 0.02, 1 / 30, 0.05, 0.1, 0.2, 0.3]:
        for lab, s2 in (('s2=1', 1.0), ('s2=1-s3', 1.0 - s3)):
            vals = best_fixed(c, s2, s3, rng, 8, 4000)
            F = min(v for _, v in vals)
            prof.append({'s3': s3, 's2': s2, 'edge': lab, 'min': F, '2s3^6': 2 * s3 ** 6,
                         'ratio_to_2s3^6': F / (2 * s3 ** 6), 'all': sorted(v for _, v in vals)[:4]})
            print('core0', lab, 's3=%.4f F=%.6e 2s3^6=%.6e ratio=%.6f' % (s3, F, 2 * s3 ** 6, F / (2 * s3 ** 6)), flush=True)
    res['4x11_core0_profile'] = prof
    save(res)
    # (b) 5x8 core 83
    r = get('5x8', 83); c = Core(r['edges'], r['m']); h = c.h
    Vt, s2t, s3t = decode_track_z(c, r['z_best'], r['m'])
    print('core83 track point F (mine) = %.4e at s2=%.7f s3=%.7f' % (c.F(Vt, s2t, s3t), s2t, s3t), flush=True)
    states = [('corner', 1 - h, h), ('track_point', s2t, s3t)]
    for s2 in [0.9617, 0.9625, 0.965, 0.97, 0.98, 0.99, 1.0]:
        states.append(('2m_edge', s2, h))
    for s3 in [0.0386, 0.0389, 0.0395, 0.040, 0.042, 0.045]:
        states.append(('triangle_edge', 1 - s3, s3))
    b = []
    for lab, s2, s3 in states:
        vals = best_fixed(c, s2, s3, rng, 6, 5000, V0s=[Vt])
        warm = [v for k, v in vals if k == 'warm'][0]
        rnd = sorted(v for k, v in vals if k == 'rand')
        b.append({'label': lab, 's2': s2, 's3': s3, 's3_over_h': s3 / h, 'warm_from_track_V': warm,
                  'rand_best': rnd[0], 'rand_sorted': rnd, 'min': min(warm, rnd[0])})
        print('core83 %-13s s2=%.6f s3=%.6f s3/h=%.4f warm=%.4e rand_best=%.4e (%.0fs)' % (
            lab, s2, s3, s3 / h, warm, rnd[0], time.time() - t00), flush=True)
        res['5x8_core83'] = b
        save(res)
    # (c) monotonicity profiles for more cores
    more = [('4x11', 17), ('4x11', 1), ('5x8', 43), ('5x8', 72)]
    for src, i in more:
        r = get(src, i); c = Core(r['edges'], r['m']); h = c.h
        pr = []
        for fac in [0.5, 1.0, 1.5, 2.5, 5.0]:
            s3 = fac * h
            row = {'s3': s3, 's3_over_h': fac}
            for lab, s2 in (('s2=1', 1.0), ('s2=1-s3', 1.0 - s3)):
                vals = best_fixed(c, s2, s3, rng, 5, 3000)
                row[lab] = min(v for _, v in vals)
            pr.append(row)
            print(src, i, 's3/h=%.2f F(s2=1)=%.4e F(s2=1-s3)=%.4e (%.0fs)' % (fac, row['s2=1'], row['s2=1-s3'], time.time() - t00), flush=True)
            res['profile_%s_%d' % (src, i)] = pr
            save(res)
    print('done', time.time() - t00)
