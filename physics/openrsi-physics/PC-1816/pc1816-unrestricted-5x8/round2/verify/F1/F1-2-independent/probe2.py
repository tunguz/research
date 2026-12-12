#!/usr/bin/env python3
"""Verifier F1-2, part 3b: along the X8, X0 and segment (d334) directions, where the track's
near5 cliques lose incompatibilities at s <= 0.002, search own cliques on a larger pool at
s = 0.002, 0.0005, 0.0001.  Writes probe2.json."""
import os, sys, json, itertools, time
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import Model, G_from_json
from probe_near import graph_clique

OUT = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
I3 = np.eye(3) / 3


def main():
    m = Model()
    pts = {p['label']: G_from_json(p['G']) for p in json.load(open(LAND + '/pts_landscape2.json'))}
    cl = {}
    cl.update(json.load(open(LAND + '/point_clique.json')))
    cl.update(json.load(open(LAND + '/point_clique_b.json')))
    pool = set(cl['I3']['clique'])
    for lab in ['near5_d334', 'near5_X10', 'near5_R6', 'near5_X8', 'near5_X0', 'near5_R1', 'seg0.3250',
                'mid_X8', 'mid_X0', 'X8', 'X0', 'seg0.3167']:
        pool |= set(cl[lab]['clique'])
    pool = sorted(pool)
    outf = OUT + '/probe2.json'
    res = json.load(open(outf)) if os.path.exists(outf) else {}
    res['pool_size'] = len(pool)
    print('pool', len(pool), flush=True)
    for base in ['X8', 'X0', 'd334']:
        for s in [0.002, 0.0005, 0.0001]:
            key = f'{base}@{s}'
            if key in res:
                continue
            t0 = time.time()
            G = I3 + s * (pts[base] - I3)
            cw, comp, nunc = graph_clique(m, G, pool, 60)
            res[key] = {'clique': cw, 'size': len(cw), 'complete_within_pool': comp,
                        'eig_dev_max': float(np.abs(np.linalg.eigvalsh(G) - 1 / 3).max()),
                        'n_uncertified_negative': nunc, 'time_s': time.time() - t0}
            json.dump(res, open(outf, 'w'), indent=1)
            print(key, len(cw), comp, round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    main()
