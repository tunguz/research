"""Verifier F2-4: re-check the stored pairwise-incompatible word sets at the 180
sampled states (and the 15 rechecked ones) with the independent oracle."""
import itertools, json, sys, time
import numpy as np
from indep import Model, hm

U = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data/'

def max_clique_bruteforce(nodes, adj):
    best = []
    def rec(R, P):
        nonlocal best
        if len(R) > len(best):
            best = list(R)
        if len(R) + len(P) <= len(best):
            return
        for i, v in enumerate(P):
            rec(R + [v], [u for u in P[i + 1:] if u in adj[v]])
    rec([], list(nodes))
    return best

if __name__ == '__main__':
    out = sys.argv[1]
    M = Model()
    pts = [dict(p, src='sample_cliques') for p in json.load(open(U + 'sample_cliques.json'))]
    for f in ['sample_far_a.json', 'sample_far_b.json', 'sample_far_t.json']:
        pts += [dict(p, src=f) for p in json.load(open(U + f))['points']]
    rech = json.load(open(U + 'recheck_low.json'))
    rkey = {tuple(np.round(r['G_hvec'], 12)): r for r in rech}
    res = []
    t0 = time.time()
    for k, p in enumerate(pts):
        G = hm(p['G_hvec'])
        words = list(p['words'])
        r = rkey.get(tuple(np.round(p['G_hvec'], 12)))
        rec = None
        if r is not None:
            rec = list(r['words'])
        rows = {}
        for label, ws in [('orig', words), ('recheck', rec)]:
            if ws is None:
                continue
            adj = {w: set() for w in ws}
            dmin = np.inf
            ncomp = 0
            close = 0
            for u, v in itertools.combinations(ws, 2):
                d, kind = M.dist(M.elig[u] & M.elig[v], G)
                thr = 3e-7 if kind == 'lp' else 1e-7
                if d > thr:
                    adj[u].add(v); adj[v].add(u)
                    dmin = min(dmin, d)
                    if d < 1e-4:
                        close += 1
                else:
                    ncomp += 1
            c = max_clique_bruteforce(ws, adj)
            # single-word membership in W (each word excludable alone)
            notW = None  # single-word W check skipped (time)
            rows[label] = {'n_words': len(ws), 'claimed': (p['clique'] if label == 'orig' else r['new_clique']),
                           'pairs_compatible_here': ncomp, 'verified_clique': len(c),
                           'min_dist_incompatible_pairs': float(dmin), 'pairs_dist_below_1e-4': close,
                           'words_not_singly_excludable': notW}
        Gm = G
        res.append({'idx': k, 'src': p['src'], 'dist_3G_minus_I': float(np.linalg.norm(3 * Gm - np.eye(3))),
                    'trace': float(np.trace(Gm).real), 'min_eig': float(np.linalg.eigvalsh(Gm).min()), **rows})
        if k % 10 == 0 or k == len(pts) - 1:
            json.dump(res, open(out, 'w'))
            print(k, round(time.time() - t0, 1), rows, flush=True)
    json.dump(res, open(out, 'w'))
    print('done', time.time() - t0)
