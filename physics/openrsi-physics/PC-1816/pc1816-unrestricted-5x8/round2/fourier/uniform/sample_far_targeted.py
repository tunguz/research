#!/usr/bin/env python3
"""Sample marginals G in W beyond the certified ball (||3G - I||_F > RMIN):
random directions D from I/3, t = frac * tmax(D) inside the exact cut polytope,
membership in W re-checked by the 2187 single-word SDPs; at each point a clique
lower bound on the number of Bob settings (largest set of pairwise
not-jointly-excludable words found in a random pool).  Numerical only.
Usage: sample_far.py NPTS POOL SEED RMIN OUT.json"""
import itertools, json, sys, time
import numpy as np
from geom import Geometry
from oracle import Oracle, hvec, hmat, TW
from clique_fixed import max_clique
from cliquetree import exact_cut_floats

if __name__ == '__main__':
    npts, pool_n, seed, rmin, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
    g = Geometry(); o = Oracle(g)
    Hs = exact_cut_floats('cert/exact_cuts_c1.json')
    A = np.array([hvec(H) * TW for H in Hs])
    rng = np.random.default_rng(seed)
    I3 = hvec(np.eye(3) / 3)
    res = []; t0 = time.time(); tries = 0
    while len(res) < npts:
        tries += 1
        d = 0.15 * rng.normal(size=9); d[:3] -= d[:3].mean()
        al = rng.uniform(0, 1)
        d += al * np.array([-1, -1, 2, 0, 0, 0, 0, 0, 0]) / np.sqrt(6)
        off = rng.normal(size=4); off /= np.linalg.norm(off)
        d[5:9] += (1 - al) * off
        a = A @ d; b = A @ I3
        neg = a < -1e-12
        if not neg.any():
            continue
        tmax = np.min(-b[neg] / a[neg])
        frac = rng.uniform(0.5, 0.98)
        x = I3 + frac * tmax * d
        G = hmat(x)
        dist = float(np.linalg.norm(3 * G - np.eye(3)))
        if dist <= rmin:
            continue
        if min(o.margin_fixed(g.elig[w], G) for w in range(g.nw)) < -1e-8:
            continue
        pool = sorted(rng.choice(g.nw, pool_n, replace=False).tolist())
        adj = {w: set() for w in pool}
        for u, v in itertools.combinations(pool, 2):
            if o.margin_fixed(g.elig[u] & g.elig[v], G) < -1e-7:
                adj[u].add(v); adj[v].add(u)
        c = max_clique(adj, pool)
        res.append({'G_hvec': [float(t) for t in x], 'dist_3G_minus_I': dist, 'frac_of_tmax': float(frac),
                    'clique': len(c), 'words': [int(w) for w in c]})
        json.dump({'tries': tries, 'points': res}, open(out, 'w'))
        print(len(res), 'dist %.3f frac %.2f clique %d  %.0fs' % (dist, frac, len(c), time.time() - t0), flush=True)
