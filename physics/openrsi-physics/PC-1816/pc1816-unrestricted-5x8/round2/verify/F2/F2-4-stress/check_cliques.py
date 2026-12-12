#!/usr/bin/env python3
"""Independent re-check of the track's sampled-state clique claims (claim F2-4).
For each of the 180 sampled marginals G (data/sample_cliques.json and
data/sample_far_{a,b,t}.json; for the 15 points with clique < 7 the words from
data/recheck_low.json), check every pair of the reported clique with the
independent oracle indep_geom.Geo.dist (CVXPY/Clarabel + numpy separator check).
Also checks that each G is Hermitian PSD with trace 1 and recomputes
||3G - I||_F.  Writes results JSON.  Usage: check_cliques.py WORKER NWORKERS OUT.json
Numerical."""
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_geom import Geo, hmat  # noqa: E402

SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def load_points():
    pts = []
    for p in json.load(open(os.path.join(SRC, 'sample_cliques.json'))):
        p = dict(p)
        p['src'] = 'sample_cliques'
        pts.append(p)
    for f in 'abt':
        for p in json.load(open(os.path.join(SRC, 'sample_far_%s.json' % f)))['points']:
            p = dict(p)
            p['src'] = 'sample_far_' + f
            pts.append(p)
    rec = json.load(open(os.path.join(SRC, 'recheck_low.json')))
    for p in pts:
        p['final_words'] = list(p['words'])
        p['final_from'] = 'original'
        if p['clique'] < 7:
            m = [r for r in rec if np.allclose(r['G_hvec'], p['G_hvec'], atol=0, rtol=0)]
            assert len(m) == 1, ('recheck match', len(m))
            p['final_words'] = list(m[0]['words'])
            p['final_from'] = 'recheck_low'
    return pts


if __name__ == '__main__':
    wk, nwk, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    g = Geo()
    pts = load_points()
    assert len(pts) == 180
    res = []
    t0 = time.time()
    for k, p in enumerate(pts):
        if k % nwk != wk:
            continue
        G = hmat(p['G_hvec'])
        ev = np.linalg.eigvalsh(G)
        dist = float(np.linalg.norm(3 * G - np.eye(3)))
        W = p['final_words']
        pairs = []
        for u, v in itertools.combinations(W, 2):
            r = g.dist([u, v], G)
            pairs.append({'u': int(u), 'v': int(v), 'd': r['d'], 'margin': r['margin'], 'delta': r['delta'],
                          'status': r['status'], 'nL': r['nL'], 'nP': r['nP']})
        res.append({'idx': k, 'src': p['src'], 'final_from': p['final_from'], 'claimed_clique': len(W),
                    'trace': float(np.trace(G).real), 'min_eig': float(ev[0]), 'dist': dist,
                    'dist_reported': p['dist_3G_minus_I'], 'words': [int(w) for w in W], 'pairs': pairs})
        json.dump(res, open(out, 'w'))
        md = min(q['d'] for q in pairs)
        mm = min(q['margin'] for q in pairs)
        print(k, p['src'], 'k=%d' % len(W), 'dist %.3f' % dist, 'min d %.2e min cert margin %.2e' % (md, mm),
              '%.0fs' % (time.time() - t0), flush=True)
