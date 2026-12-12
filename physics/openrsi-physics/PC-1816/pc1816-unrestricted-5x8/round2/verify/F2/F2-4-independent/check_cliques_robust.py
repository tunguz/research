"""Verifier F2-4: sensitivity of the clique bounds to the incompatibility threshold
(store every pair distance; recompute max clique with thresholds 1e-7..1e-3)."""
import itertools, json, sys, time
import numpy as np
from indep import Model, hm
from check_cliques import max_clique_bruteforce, U
if __name__ == '__main__':
    out = sys.argv[1]
    M = Model()
    pts = [dict(p, src='sample_cliques') for p in json.load(open(U + 'sample_cliques.json'))]
    for f in ['sample_far_a.json', 'sample_far_b.json', 'sample_far_t.json']:
        pts += [dict(p, src=f) for p in json.load(open(U + f))['points']]
    rech = {tuple(np.round(r['G_hvec'], 12)): r for r in json.load(open(U + 'recheck_low.json'))}
    THR = [1e-7, 1e-6, 1e-5, 1e-4, 1e-3]
    res = []
    for k, p in enumerate(pts):
        G = hm(p['G_hvec'])
        r = rech.get(tuple(np.round(p['G_hvec'], 12)))
        ws = sorted(set(p['words']) | set(r['words'] if r else []))
        D = {}
        for u, v in itertools.combinations(ws, 2):
            d, kind = M.dist(M.elig[u] & M.elig[v], G)
            D[(u, v)] = d / (3.0 if kind == 'lp' else 1.0)
        row = {'idx': k, 'src': p['src']}
        for thr in THR:
            adj = {w: set() for w in ws}
            for (u, v), d in D.items():
                if d > thr:
                    adj[u].add(v); adj[v].add(u)
            row['clique_thr_%g' % thr] = len(max_clique_bruteforce(ws, adj))
        res.append(row)
    json.dump(res, open(out, 'w'))
    import collections
    for thr in THR:
        h = collections.Counter(x['clique_thr_%g' % thr] for x in res)
        print(thr, 'min', min(h), sorted(h.items()), flush=True)
