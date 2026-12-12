#!/usr/bin/env python3
"""Fresh adversarial samples of W beyond the certified ball (claim F2-4).
Proposals: I/3 + frac*tmax*D inside the track's exact cut polytope (valid outer
bound of W), D either a random traceless direction or a direction toward the
G33 = 0.4 face mixed with random off-diagonal parts INCLUDING G12 (the track's
targeted sampler only used G13/G23).  Only points with ||3G-I||_F > RMIN kept.
Membership in W: all 2187 single-word distances <= 1e-8 (track fast oracle,
repro/ copy).  Clique: random pool, track oracle with robust threshold d > THR,
maximum clique, then every pair re-verified with the independent oracle.
Numerical.  Usage: new_far_samples.py NPTS POOL SEED RMIN MODE OUT.json [MINUTES]"""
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
from geom import Geometry, zfloat  # noqa: E402
from oracle import Oracle, hmat, hvec, TW  # noqa: E402
from indep_geom import Geo  # noqa: E402
from robust_clique import max_clique  # noqa: E402

CUTS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/cert/exact_cuts_c1.json'

if __name__ == '__main__':
    npts, pool_n, seed, rmin, mode, out = (int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]),
                                          float(sys.argv[4]), sys.argv[5], sys.argv[6])
    minutes = float(sys.argv[7]) if len(sys.argv) > 7 else 8
    thr = 1e-5
    g = Geometry()
    o = Oracle(g)
    ig = Geo()
    Hs = []
    for c in json.load(open(CUTS))['cuts']:
        H = np.array([[zfloat(tuple(c['H'][i][j])) for j in range(3)] for i in range(3)])
        Hs.append(H / np.linalg.norm(H))
    A = np.array([hvec(H) * TW for H in Hs])
    rng = np.random.default_rng(seed)
    I3 = hvec(np.eye(3) / 3)
    res, tries, wtests = [], 0, 0
    t0 = time.time()
    while len(res) < npts and time.time() - t0 < minutes * 60:
        tries += 1
        if mode == 'random':
            d = rng.normal(size=9)
        else:
            al = rng.uniform(0.2, 1.0)
            d = 0.1 * rng.normal(size=9)
            d[:3] += al * np.array([-1, -1, 2]) / np.sqrt(6)
            off = rng.normal(size=6)
            off /= np.linalg.norm(off)
            d[3:9] += (1 - al) * off
        d[:3] -= d[:3].mean()
        a = A @ d
        b = A @ I3
        neg = a < -1e-12
        if not neg.any():
            continue
        tmax = np.min(-b[neg] / a[neg])
        frac = rng.uniform(0.6, 1.0)
        x = I3 + frac * tmax * d
        G = hmat(x)
        dist = float(np.linalg.norm(3 * G - np.eye(3)))
        if dist <= rmin or np.linalg.eigvalsh(G)[0] < 0:
            continue
        wtests += 1
        ok = True
        for w in range(g.nw):
            m = o.margin_fixed(g.elig[w], G)
            if np.isnan(m) or m < -1e-8:
                ok = False
                break
        if not ok:
            continue
        pool = sorted(rng.choice(g.nw, pool_n, replace=False).tolist())
        adj = {w: set() for w in pool}
        for u, v in itertools.combinations(pool, 2):
            m = o.margin_fixed(g.elig[u] & g.elig[v], G)
            if np.isnan(m) or m < -thr:
                adj[u].add(v)
                adj[v].add(u)
        c = max_clique(adj, pool)
        ver = [ig.dist([u, v], G) for u, v in itertools.combinations(c, 2)]
        rec = {'G_hvec': [float(t) for t in x], 'dist': dist, 'frac': float(frac), 'clique': len(c),
               'words': [int(w) for w in c], 'indep_min_d': min(r['d'] for r in ver),
               'indep_min_margin': min(r['margin'] for r in ver),
               'indep_ok': all(r['d'] > thr and r['margin'] > 0 for r in ver)}
        res.append(rec)
        json.dump({'mode': mode, 'seed': seed, 'rmin': rmin, 'pool': pool_n, 'tries': tries, 'W_tests': wtests,
                   'points': res}, open(out, 'w'), indent=1)
        print(len(res), 'dist %.3f frac %.2f clique %d indep_ok %s min d %.1e  tries %d wtests %d  %.0fs' % (
            dist, frac, len(c), rec['indep_ok'], rec['indep_min_d'], tries, wtests, time.time() - t0), flush=True)
    json.dump({'mode': mode, 'seed': seed, 'rmin': rmin, 'pool': pool_n, 'tries': tries, 'W_tests': wtests,
               'points': res, 'time': round(time.time() - t0, 1)}, open(out, 'w'), indent=1)
    print('done', len(res), 'points', tries, 'tries', wtests, 'W tests', flush=True)
