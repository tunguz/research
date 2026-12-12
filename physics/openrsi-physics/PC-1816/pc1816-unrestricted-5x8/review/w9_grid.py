#!/usr/bin/env python3
"""Which diagonal states G = diag(g0, g1, g2), g0 <= g1 <= g2, lie in W of the nine-basis configuration?
(w9_supports.py shows W contains only diagonal G; the configuration is symmetric under coordinate permutations.)
Tests every one of the 19,683 words at each grid point (step 0.02) and a few extra points.
Usage: w9_grid.py [PROCS]       Output: results/w9_grid.jsonl.   NUMERICAL."""
import common
import json
import multiprocessing as mp
import os
import sys


def job(g):
    import numpy as np
    import core
    geo = core.Geo(core.alice_from('e57', common.NINE))
    G = np.diag(g).astype(complex)
    bad = 0
    for wi in range(geo.nw):
        if not core.word_test(geo, G, wi)[0]:
            bad += 1
            break
    return {'g': [round(float(x), 4) for x in g], 'in_W': bad == 0}


if __name__ == '__main__':
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    pts, step, g0 = [], 0.02, 0.16
    while g0 <= 1 / 3 + 1e-9:
        g1 = g0
        while g1 <= (1 - g0) / 2 + 1e-9:
            pts.append((g0, g1, 1 - g0 - g1))
            g1 += step
        g0 += step
    pts += [(1 / 3, 1 / 3, 1 / 3), (0.33, 0.33, 0.34), (0.32, 0.34, 0.34), (0.325, 0.325, 0.35), (0.31, 0.345, 0.345),
            (0.2857, 0.2857, 0.4286), (0.18, 0.41, 0.41)]
    res = []
    with open(os.path.join(common.RES, 'w9_grid.jsonl'), 'w') as out, mp.Pool(procs) as pool:
        for r in pool.imap(job, pts):
            res.append(r)
            out.write(json.dumps(r) + '\n')
    inside = [r['g'] for r in res if r['in_W']]
    print('grid points', len(res), 'in W', len(inside))
    for g in inside:
        print('  ', g)
