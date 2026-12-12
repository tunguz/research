#!/usr/bin/env python3
"""Is each fixed far point in W?  For every one of the 2187 single words,
distance from G to C({w}) with the track's fast oracle (copy in repro/), then
the 12 worst words re-checked with the independent oracle (indep_geom).
Also checks the singleton columns used in the track's integer covers.
Usage: check_inW.py TAG[,TAG...] OUT.json   Numerical."""
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
sys.path.insert(0, HERE)
from geom import Geometry  # noqa: E402  (track copy, ROOT path patched)
from oracle import Oracle, hmat  # noqa: E402
from indep_geom import Geo  # noqa: E402

SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'
PTS = {
    'I': [1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0, 0, 0],
    'Q3': [0.30833083308330833, 0.30833083308330833, 0.3833383338333833, 0, 0, 0, 0, 0, 0],
    'D04': [0.3, 0.3, 0.4, 0, 0, 0, 0, 0, 0],
    'F2': [0.3, 0.31, 0.39, 0, 0, 0, 0, 0, 0],
    'F3': [0.3, 0.3, 0.4, 0.03, 0, 0, 0, 0, 0],
    'F4': [0.3, 0.3, 0.4, 0, 0.03, 0, 0, 0, 0],
    'F6': [0.3, 0.3, 0.4, 0.045, 0, 0, 0, 0, 0],
    'Q1': [0.325, 0.325, 0.35, 0, 0, 0, 0, 0, 0],
    'CEN': [0.3170833170833171, 0.3170833170833171, 0.36583336583336584, 0, 0, 0, 0, 0, 0],
}

if __name__ == '__main__':
    tags, out = sys.argv[1].split(','), sys.argv[2]
    g = Geometry()
    o = Oracle(g)
    ig = Geo()
    res = {}
    if os.path.exists(out):
        res = json.load(open(out))
    for tag in tags:
        t0 = time.time()
        G = hmat(PTS[tag])
        G = G / np.trace(G).real
        m = np.array([o.margin_fixed(g.elig[w], G) for w in range(g.nw)])   # = -distance
        m = np.where(np.isnan(m), -np.inf, m)
        order = np.argsort(m)
        worst = [int(w) for w in order[:12]]
        indep = {str(w): ig.dist([w], G) for w in worst}
        # singleton columns in the track's integer cover (if any): words whose column is a singleton
        sing = []
        f = os.path.join(SRC, 'fixed_%s.json' % tag)
        if os.path.exists(f):
            d = json.load(open(f))
            cols = [int(h, 16) for h in d['cols']]
            sing = [c.bit_length() - 1 for c in cols if c and (c & (c - 1)) == 0]
        res[tag] = {'G_hvec': PTS[tag], 'min_track_margin': float(m.min()),
                    'n_words_dist_gt_1e-7': int((m < -1e-7).sum()), 'n_words_dist_gt_1e-5': int((m < -1e-5).sum()),
                    'n_words_dist_gt_1e-3': int((m < -1e-3).sum()),
                    'worst_words': worst, 'worst_track_margins': [float(m[w]) for w in worst],
                    'worst_indep': indep, 'singleton_cols_in_track_colset': sing[:50],
                    'singleton_track_margins': [float(m[w]) for w in sing[:50]],
                    'time': round(time.time() - t0, 1)}
        json.dump(res, open(out, 'w'), indent=1)
        print(tag, 'min track margin %.3e' % m.min(), '#dist>1e-7: %d, >1e-5: %d, >1e-3: %d' % (
            res[tag]['n_words_dist_gt_1e-7'], res[tag]['n_words_dist_gt_1e-5'], res[tag]['n_words_dist_gt_1e-3']),
            'indep worst d: %s' % ['%.2e' % indep[str(w)]['d'] for w in worst[:4]],
            'singletons %d' % len(sing), '%.0fs' % (time.time() - t0), flush=True)
