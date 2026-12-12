"""Verifier F2-4: independent clique lower bounds (pairwise non-co-excludable
words) at Q1 = diag(.325,.325,.35), the W centre, and the far fixed points.
A k-clique gives fractional cover >= k (dual = indicator of the clique)."""
import itertools, json, sys, time
import numpy as np
from indep import Model, hm

U = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data/'

def greedy_cliques(ws, adj, rng, tries=3000):
    best = []
    for _ in range(tries):
        order = list(ws)
        rng.shuffle(order)
        order.sort(key=lambda w: -len(adj[w]) * (0.5 + rng.random()))
        C = []
        cand = set(ws)
        for w in order:
            if w in cand:
                C.append(w)
                cand &= adj[w]
        if len(C) > len(best):
            best = C
    return best

def exact_clique(ws, adj, best, tmax):
    t0 = time.time()
    best = list(best)
    def rec(R, P):
        nonlocal best
        if time.time() - t0 > tmax:
            raise TimeoutError
        if len(R) > len(best):
            best = list(R)
        if len(R) + len(P) <= len(best):
            return
        # simple coloring bound
        P = sorted(P, key=lambda w: -len(adj[w] & set(P)))
        for i, v in enumerate(P):
            if len(R) + len(P) - i <= len(best):
                return
            rec(R + [v], [u for u in P[i + 1:] if u in adj[v]])
    try:
        rec([], list(ws))
        return best, True
    except TimeoutError:
        return best, False

if __name__ == '__main__':
    out = sys.argv[1]
    pool_n = int(sys.argv[2])
    M = Model()
    pts = {'Q1': [0.325, 0.325, 0.35, 0, 0, 0, 0, 0, 0],
           'CEN': json.load(open(U + 'wcenter.json'))['center']}
    extra = set()
    for t in ['Q3', 'D04']:
        extra |= set(int(k) for k in json.load(open(U + 'fixed_%s.json' % t))['mu'])
    rng = np.random.default_rng(20261207)
    res = {}
    for name, gv in pts.items():
        G = hm(gv)
        G = G / np.trace(G).real
        t0 = time.time()
        pool = sorted(set(rng.choice(M.nw, pool_n, replace=False).tolist()) | extra)
        # drop words not singly excludable (they make the state hopeless anyway)
        bad = [w for w in pool if not M.feasible(M.elig[w], G)]
        pool = [w for w in pool if w not in set(bad)]
        adj = {w: set() for w in pool}
        for u, v in itertools.combinations(pool, 2):
            d, kind = M.dist(M.elig[u] & M.elig[v], G)
            if d > (3e-7 if kind == 'lp' else 1e-7):
                adj[u].add(v); adj[v].add(u)
        g = greedy_cliques(pool, adj, rng)
        c, exact = exact_clique(pool, adj, g, 60)
        # robustness: min pair distance inside the clique
        dmin = min((M.dist(M.elig[u] & M.elig[v], G)[0] for u, v in itertools.combinations(c, 2)), default=None)
        res[name] = {'G_hvec': list(map(float, gv)), 'pool': len(pool), 'not_singly_excludable_in_pool': len(bad),
                     'greedy': len(g), 'clique': len(c), 'clique_exact_in_pool': exact,
                     'words': [int(w) for w in c], 'min_pair_dist': dmin, 'time_s': time.time() - t0}
        json.dump(res, open(out, 'w'), indent=1)
        print(name, {k: v for k, v in res[name].items() if k != 'words'}, flush=True)
