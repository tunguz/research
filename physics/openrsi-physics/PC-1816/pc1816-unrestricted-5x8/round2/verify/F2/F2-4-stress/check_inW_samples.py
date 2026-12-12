#!/usr/bin/env python3
"""Spot check that sampled far points lie in W: all 2187 single-word distances
with the track's fast oracle (repro/ copy), the 8 worst words re-checked with the
independent oracle.  Usage: check_inW_samples.py IDX[,IDX...] OUT.json  Numerical."""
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
from geom import Geometry  # noqa: E402
from oracle import Oracle, hmat  # noqa: E402
from indep_geom import Geo  # noqa: E402
from check_cliques import load_points  # noqa: E402

if __name__ == '__main__':
    idxs = [int(t) for t in sys.argv[1].split(',')]
    out = sys.argv[2]
    g = Geometry()
    o = Oracle(g)
    ig = Geo()
    pts = load_points()
    res = []
    for idx in idxs:
        t0 = time.time()
        G = hmat(pts[idx]['G_hvec'])
        m = np.array([o.margin_fixed(g.elig[w], G) for w in range(g.nw)])
        m = np.where(np.isnan(m), -np.inf, m)
        worst = [int(w) for w in np.argsort(m)[:8]]
        ind = [ig.dist([w], G)['d'] for w in worst]
        rec = {'idx': idx, 'src': pts[idx]['src'], 'dist': pts[idx]['dist_3G_minus_I'],
               'min_track_margin': float(m.min()), 'worst_words': worst, 'indep_d_worst': ind,
               'max_indep_d_worst': max(ind), 'time': round(time.time() - t0, 1)}
        res.append(rec)
        json.dump(res, open(out, 'w'), indent=1)
        print(json.dumps(rec), flush=True)
