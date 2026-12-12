#!/usr/bin/env python3
"""Landscape sampling: random points G of W (hit-and-run inside the exact cut
polytope, membership in W re-checked by the single-word SDPs), and at each a
lower bound on the number of Bob settings at that fixed state: the size of a
largest set of pairwise not-jointly-excludable words found in a random pool
(clique number of the incompatibility graph restricted to the pool).
Numerical only (Clarabel).  Usage: sample_cliques.py NPTS POOL SEED OUT.json"""
import itertools
import json
import sys
import time

import numpy as np
from scipy.optimize import linprog

from geom import Geometry
from oracle import Oracle, hvec, hmat, TW
from clique_fixed import max_clique
from cliquetree import exact_cut_floats

if __name__ == '__main__':
    npts, pool_n, seed, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    g = Geometry()
    o = Oracle(g)
    Hs = exact_cut_floats('cert/exact_cuts_c1.json')
    A = np.array([hvec(H) * TW for H in Hs])
    rng = np.random.default_rng(seed)
    x = hvec(hmat(json.load(open('data/wcenter.json'))['center']))
    res = []
    t0 = time.time()
    while len(res) < npts:
        # hit-and-run step in the trace-one plane
        d = rng.normal(size=9)
        d[:3] -= d[:3].mean()
        a = A @ d
        bnd = A @ x
        lo, hi = -np.inf, np.inf
        for ai, bi in zip(a, bnd):
            if ai > 1e-12:
                lo = max(lo, -bi / ai)
            elif ai < -1e-12:
                hi = min(hi, -bi / ai)
        if not (np.isfinite(lo) and np.isfinite(hi)):
            continue
        x = x + rng.uniform(lo, hi) * d
        G = hmat(x)
        inW = min(o.margin_fixed(g.elig[w], G) for w in range(g.nw)) > -1e-8
        if not inW:
            continue
        pool = sorted(rng.choice(g.nw, pool_n, replace=False).tolist())
        adj = {w: set() for w in pool}
        for u, v in itertools.combinations(pool, 2):
            if o.margin_fixed(g.elig[u] & g.elig[v], G) < -1e-7:
                adj[u].add(v)
                adj[v].add(u)
        c = max_clique(adj, pool)
        res.append({'G_hvec': [float(t) for t in x], 'dist_3G_minus_I': float(np.linalg.norm(3 * G - np.eye(3))),
                    'clique': len(c), 'words': [int(w) for w in c]})
        json.dump(res, open(out, 'w'))
        print(len(res), 'dist %.3f clique %d  %.0fs' % (res[-1]['dist_3G_minus_I'], len(c), time.time() - t0), flush=True)
