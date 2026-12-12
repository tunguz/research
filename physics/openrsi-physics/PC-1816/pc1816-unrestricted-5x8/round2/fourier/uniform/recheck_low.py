#!/usr/bin/env python3
"""Re-examine sampled points whose clique bound was < 7 with larger random pools
(numerical).  Usage: recheck_low.py OUT.json POOL"""
import itertools, json, sys
import numpy as np
from geom import Geometry
from oracle import Oracle, hmat
from clique_fixed import max_clique
if __name__ == '__main__':
    out, pool_n = sys.argv[1], int(sys.argv[2])
    g = Geometry(); o = Oracle(g)
    pts = json.load(open('data/sample_cliques.json'))
    for f in ['data/sample_far_a.json', 'data/sample_far_b.json', 'data/sample_far_t.json']:
        pts += json.load(open(f))['points']
    low = [p for p in pts if p['clique'] < 7]
    rng = np.random.default_rng(99)
    res = []
    for p in low:
        G = hmat(p['G_hvec'])
        best = list(p['words'])
        for rep in range(3):
            pool = sorted(set(rng.choice(g.nw, pool_n, replace=False).tolist()) | set(best))
            adj = {w: set() for w in pool}
            for u, v in itertools.combinations(pool, 2):
                if o.margin_fixed(g.elig[u] & g.elig[v], G) < -1e-7:
                    adj[u].add(v); adj[v].add(u)
            c = max_clique(adj, pool)
            if len(c) > len(best):
                best = c
            if len(best) >= 7:
                break
        res.append({'dist': p['dist_3G_minus_I'], 'old_clique': p['clique'], 'new_clique': len(best),
                    'words': [int(w) for w in best], 'G_hvec': p['G_hvec']})
        json.dump(res, open(out, 'w'))
        print(round(p['dist_3G_minus_I'], 3), p['clique'], '->', len(best), flush=True)
