#!/usr/bin/env python3
"""Pairwise incompatibility graph of words at a fixed G and its max clique
(numerical).  Usage: clique_fixed.py 'hvec csv' NWORDS SEED"""
import json, sys, time, itertools
import numpy as np
from geom import Geometry
from oracle import Oracle, hmat

def max_clique(adj, V, lim=200000):
    best = []
    cnt = [0]
    def bk(R, P):
        cnt[0] += 1
        if cnt[0] > lim: return
        if len(R) > len(best): best[:] = R
        if len(R) + len(P) <= len(best): return
        for v in sorted(P, key=lambda u: -len(adj[u] & P)):
            bk(R + [v], P & adj[v])
            P = P - {v}
            if len(R) + len(P) <= len(best): return
    bk([], set(V))
    return best

if __name__ == '__main__':
    g = Geometry(); o = Oracle(g)
    G = hmat([float(t) for t in sys.argv[1].split(',')]); G = G / np.trace(G).real
    n = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]))
    pool = sorted(rng.choice(g.nw, n, replace=False).tolist())
    t = time.time()
    adj = {w: set() for w in pool}
    ninc = 0
    for a, b in itertools.combinations(pool, 2):
        if o.margin_fixed(g.elig[a] & g.elig[b], G) < -1e-7:
            adj[a].add(b); adj[b].add(a); ninc += 1
    c = max_clique(adj, pool)
    print(json.dumps({'G': sys.argv[1], 'pool': n, 'pairs': n*(n-1)//2, 'incompatible': ninc, 'max_clique': len(c),
                      'clique': c, 'time': round(time.time()-t, 1)}))
