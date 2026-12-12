#!/usr/bin/env python3
"""Robust clique search at selected sampled points (claim F2-4): screen a random
word pool with the track's fast oracle (copy in repro/), keep only pairs at
distance > THR (default 1e-5, i.e. 100x the track's 1e-7 threshold), find a
maximum clique, then re-verify every pair of that clique with the independent
oracle (indep_geom; certified separator margin).  Numerical.
Usage: robust_clique.py IDX[,IDX...] POOL SEED OUT.json [THR]"""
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
from check_cliques import load_points  # noqa: E402


def max_clique(adj, V):
    best = []

    def bk(R, P):
        if len(R) > len(best):
            best[:] = R
        if len(R) + len(P) <= len(best):
            return
        for v in sorted(P, key=lambda u: -len(adj[u] & P)):
            bk(R + [v], P & adj[v])
            P = P - {v}
            if len(R) + len(P) <= len(best):
                return
    bk([], set(V))
    return best


if __name__ == '__main__':
    idxs = [int(t) if t.lstrip('-').isdigit() else t for t in sys.argv[1].split(',')]
    EXTRA = {'Q1': [0.325, 0.325, 0.35, 0, 0, 0, 0, 0, 0],
             'CEN': [0.3170833170833171, 0.3170833170833171, 0.36583336583336584, 0, 0, 0, 0, 0, 0]}
    pool_n, seed, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    thr = float(sys.argv[5]) if len(sys.argv) > 5 else 1e-5
    g = Geometry()
    o = Oracle(g)
    ig = Geo()
    pts = load_points()
    rng = np.random.default_rng(seed)
    res = []
    for idx in idxs:
        t0 = time.time()
        if isinstance(idx, str):
            p = {'src': idx, 'G_hvec': EXTRA[idx], 'final_words': []}
        else:
            p = pts[idx]
        G = hmat(p['G_hvec'])
        G = G / np.trace(G).real
        pool = sorted(set(rng.choice(g.nw, pool_n, replace=False).tolist()) | set(p['final_words']))
        adj = {w: set() for w in pool}
        for u, v in itertools.combinations(pool, 2):
            m = o.margin_fixed(g.elig[u] & g.elig[v], G)
            if np.isnan(m) or m < -thr:
                adj[u].add(v)
                adj[v].add(u)
        c = max_clique(adj, pool)
        ver = []
        for u, v in itertools.combinations(c, 2):
            r = ig.dist([u, v], G)
            ver.append({'u': int(u), 'v': int(v), 'd': r['d'], 'margin': r['margin']})
        ok = all(q['d'] > thr and q['margin'] > 0 for q in ver)
        rec = {'idx': idx, 'src': p['src'], 'dist': float(np.linalg.norm(3 * G - np.eye(3))), 'pool': len(pool),
               'thr': thr, 'clique': len(c), 'words': [int(w) for w in c], 'indep_all_pairs_ok': ok,
               'indep_min_d': min(q['d'] for q in ver), 'indep_min_margin': min(q['margin'] for q in ver),
               'time': round(time.time() - t0, 1)}
        res.append(rec)
        json.dump(res, open(out, 'w'), indent=1)
        print(json.dumps(rec), flush=True)
