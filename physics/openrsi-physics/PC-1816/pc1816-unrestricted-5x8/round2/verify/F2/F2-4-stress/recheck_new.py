#!/usr/bin/env python3
"""Re-examine fresh sample points whose robust clique was < 7 with a larger pool
(track fast oracle screen at d > 1e-5, then independent re-verification of every
clique pair).  Usage: recheck_new.py IN.json POOL SEED OUT.json   Numerical."""
import itertools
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
from robust_clique import max_clique  # noqa: E402

if __name__ == '__main__':
    inp, pool_n, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    thr = 1e-5
    g = Geometry()
    o = Oracle(g)
    ig = Geo()
    pts = json.load(open(inp))['points']
    rng = np.random.default_rng(seed)
    res = []
    for k, p in enumerate(pts):
        if p['clique'] >= 7:
            continue
        t0 = time.time()
        G = hmat(p['G_hvec'])
        pool = sorted(set(rng.choice(g.nw, pool_n, replace=False).tolist()) | set(p['words']))
        adj = {w: set() for w in pool}
        for u, v in itertools.combinations(pool, 2):
            m = o.margin_fixed(g.elig[u] & g.elig[v], G)
            if np.isnan(m) or m < -thr:
                adj[u].add(v)
                adj[v].add(u)
        c = max_clique(adj, pool)
        ver = [ig.dist([u, v], G) for u, v in itertools.combinations(c, 2)]
        rec = {'k': k, 'dist': p['dist'], 'old_clique': p['clique'], 'pool': len(pool), 'new_clique': len(c),
               'words': [int(w) for w in c], 'indep_min_d': min(r['d'] for r in ver),
               'indep_ok': all(r['d'] > thr and r['margin'] > 0 for r in ver), 'time': round(time.time() - t0, 1)}
        res.append(rec)
        json.dump(res, open(out, 'w'), indent=1)
        print(json.dumps(rec), flush=True)
    print('done', len(res), flush=True)
