#!/usr/bin/env python3
"""Find K words pairwise not jointly excludable anywhere in a convex piece R
(numerical).  R = polytope cuts n extra half-spaces [n ball].
Usage: clique_region.py TAG --extra X.json [--ball r --center hvec] --pool N --seed S [--need 7]"""
import argparse, json, os, sys, time, itertools
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from geom import Geometry
from oracle import Oracle, RegionOracle3, hmat, hvec, TW
from clique_fixed import max_clique

def chebyshev(Hs):
    A = np.array([hvec(H / np.linalg.norm(H)) * TW for H in Hs])
    nrm = np.array([np.linalg.norm(H / np.linalg.norm(H) - np.trace(H / np.linalg.norm(H)).real / 3 * np.eye(3)) for H in Hs])
    c = np.zeros(10); c[9] = -1
    res = linprog(c, A_ub=np.hstack([-A, nrm[:, None]]), b_ub=np.zeros(len(A)), A_eq=[[1, 1, 1, 0, 0, 0, 0, 0, 0, 0]],
                  b_eq=[1], bounds=[(None, None)] * 9 + [(0, 1)], method='highs')
    return hmat(res.x[:9]), res.x[9]

def all_cliques(adj, V, k, lim=2000):
    out = []
    def bk(R, P):
        if len(out) >= lim: return
        if len(R) == k: out.append(list(R)); return
        if len(R) + len(P) < k: return
        for v in sorted(P):
            bk(R + [v], P & adj[v])
            P = P - {v}
            if len(R) + len(P) < k: return
    bk([], set(V))
    return out

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('tag'); ap.add_argument('--cuts', default=os.path.join(HERE, 'data', 'wcuts_c1.json'))
    ap.add_argument('--extra', default=None); ap.add_argument('--ball', type=float, default=None)
    ap.add_argument('--pool', type=int, default=200); ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--need', type=int, default=7); ap.add_argument('--rounds', type=int, default=6)
    a = ap.parse_args()
    g = Geometry(); o = Oracle(g)
    cuts = [hmat(c['H']) for c in json.load(open(a.cuts))['cuts']]
    extra = [hmat(x) for x in json.load(open(a.extra))] if a.extra else []
    reg = RegionOracle3(g, cuts + extra, ball=a.ball)
    G0, rad = chebyshev(cuts + extra)
    rng = np.random.default_rng(a.seed)
    t0 = time.time()
    regcache = {}
    def reg_inc(x, y):
        k = (min(x, y), max(x, y))
        if k not in regcache:
            m, _ = reg.margin(g.elig[x] & g.elig[y])
            regcache[k] = m
        return regcache[k] < -1e-7
    best = []
    log = open(os.path.join(HERE, 'logs', 'clique_%s.log' % a.tag), 'w')
    print(json.dumps({'tag': a.tag, 'G0': [float(v) for v in hvec(G0)], 'cheb_radius': float(rad)}), file=log, flush=True)
    found = None
    for rnd in range(a.rounds):
        pool = sorted(set(rng.choice(g.nw, a.pool, replace=False).tolist()) | set(best))
        adj = {w: set() for w in pool}
        for x, y in itertools.combinations(pool, 2):
            if o.margin_fixed(g.elig[x] & g.elig[y], G0) < -1e-7:
                adj[x].add(y); adj[y].add(x)
        c0 = max_clique(adj, pool)
        # region graph on vertices of large fixed-G cliques
        cl = all_cliques(adj, pool, min(len(c0), a.need + 2), lim=300)
        verts = sorted(set(v for c in cl for v in c) | set(c0))
        radj = {w: set() for w in verts}
        for x, y in itertools.combinations(verts, 2):
            if y in adj[x] and reg_inc(x, y):
                radj[x].add(y); radj[y].add(x)
        rc = max_clique(radj, verts)
        if len(rc) > len(best): best = rc
        print(json.dumps({'round': rnd, 'fixed_max_clique': len(c0), 'region_vertices': len(verts),
                          'region_max_clique': len(rc), 'best': len(best), 'clique': best,
                          'region_tests': len(regcache), 'time': round(time.time() - t0, 1)}), file=log, flush=True)
        if len(best) >= a.need:
            found = best; break
    res = {'tag': a.tag, 'found': found is not None, 'clique': best, 'size': len(best),
           'margins': {('%d-%d' % (x, y)): regcache.get((min(x, y), max(x, y))) for x, y in itertools.combinations(best, 2)},
           'time': round(time.time() - t0, 1)}
    json.dump(res, open(os.path.join(HERE, 'data', 'clique_%s.json' % a.tag), 'w'))
    print(json.dumps({k: v for k, v in res.items() if k != 'margins'}), file=log, flush=True)
    print(json.dumps({k: v for k, v in res.items() if k != 'margins'}))
