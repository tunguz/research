#!/usr/bin/env python3
"""Step 5: the track's own profile_B8.json is NOT monotone on the 'triangle' profile
s = (1, 1-s3, s3) for 5x8 cores 43 and 86 (F(1/30) > F(1/26)).  Test whether this is an
optimizer artifact: continuation in s3 along the triangle profile with warm starts
(independent TRF fixed-state solver), seeded from (i) the track's z_best matrices moved to
s3 = 1/26 and (ii) own random starts at s3 = 1/26.  Records F(s3) for the downward and upward
continuation branches."""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent')
from myreal import Core, decode_track_z

TABLE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores/core_table.json'
OUT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C2-independent/results/continuation.json'

if __name__ == '__main__':
    cores = [(a.split(':')[0], int(a.split(':')[1])) for a in sys.argv[1:]] or [('5x8', 43), ('5x8', 86)]
    rows = json.load(open(TABLE))['cores']
    get = lambda src, i: [r for r in rows if r['source'] == src and r['index'] == i][0]
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    rng = np.random.default_rng(99991)
    t00 = time.time()
    down = [1 / 26, 0.0370, 0.0355, 1 / 30, 0.030, 0.025, 0.020, 0.015, 0.010]
    up = [1 / 26, 0.042, 0.046, 0.050, 0.0667]
    for src, i in cores:
        r = get(src, i); c = Core(r['edges'], r['m'])
        Vt, s2t, s3t = decode_track_z(c, r['z_best'], r['m'])
        s3 = 1 / 26
        seeds = [('track_V', Vt)]
        cand = []
        for k in range(8):
            F, z, _ = c.solve_fixed(1 - s3, s3, rng=rng, max_nfev=4000)
            cand.append((F, c.unpack_V(z)))
        cand.sort(key=lambda q: q[0])
        seeds.append(('rand_best_of_8', cand[0][1]))
        out = {}
        for lab, V0 in seeds:
            for bname, path in (('down', down), ('up', up)):
                V = V0
                prof = []
                for s3v in path:
                    F, z, _ = c.solve_fixed(1 - s3v, s3v, V0=V, max_nfev=6000)
                    V = c.unpack_V(z)
                    prof.append([s3v, F])
                out['%s/%s' % (lab, bname)] = prof
                print(src, i, lab, bname, ' '.join('%.4f:%.3e' % (a, b) for a, b in prof), '(%.0fs)' % (time.time() - t00), flush=True)
        # random starts directly at s3 = 1/30 on the triangle profile
        rr = sorted(c.solve_fixed(1 - 1 / 30, 1 / 30, rng=rng, max_nfev=4000)[0] for _ in range(8))
        out['rand8_at_1/30'] = rr
        print(src, i, 'random starts at s3=1/30:', ['%.3e' % v for v in rr[:4]], flush=True)
        res['%s_%d' % (src, i)] = out
        json.dump(res, open(OUT + '.tmp', 'w'), indent=1)
        os.replace(OUT + '.tmp', OUT)
    print('done', time.time() - t00)
