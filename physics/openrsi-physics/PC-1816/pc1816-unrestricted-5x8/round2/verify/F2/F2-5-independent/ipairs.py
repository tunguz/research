"""Independent pair-compatibility check over W' for the 180-word support of the symmetrised
I/3 dual (data/mu_sym_I.json keys).  A pair {w1,w2} is co-excludable at G iff G in C(E),
E = elig(w1) & elig(w2).
 step 1: incompatibility at I/3 (dist(E) = min ||3G-I||_F over C(E) n {Tr G = 1} > tol0)
 step 2: incompatibility over W' (slack(E) = max_G min_i Tr(Hhat_i G) < -tol)
 step 3: maximum clique of the W'-incompatibility graph (own Bron-Kerbosch with pivoting)
usage: ipairs.py CUTS OUTJSON
"""
import itertools
import json
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent')
from igeom import Geo, RegionOracle, load_cuts  # noqa: E402

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def max_clique(adj, n):
    best = []

    def bk(R, P, X):
        nonlocal best
        if not P and not X:
            if len(R) > len(best):
                best = list(R)
            return
        if len(R) + len(P) <= len(best):
            return
        u = max(P | X, key=lambda v: len(P & adj[v]))
        for v in list(P - adj[u]):
            bk(R + [v], P & adj[v], X & adj[v])
            P = P - {v}
            X = X | {v}
    bk([], set(range(n)), set())
    return best


def main():
    cutsf, outf = sys.argv[1:3]
    t0 = time.time()
    geo = Geo()
    S = sorted(int(k) for k in json.load(open(D + '/mu_sym_I.json'))['mu_sym'])
    n = len(S)
    o0 = RegionOracle(geo, mode='ball', r=1e-6, tol=0.0)
    inc_I = []
    dI = {}
    for i, j in itertools.combinations(range(n), 2):
        E = geo.elig[S[i]] & geo.elig[S[j]]
        v = o0.value(E)
        dI[(i, j)] = v
        if not (v <= 1e-6):
            inc_I.append((i, j))
    t1 = time.time() - t0
    cuts = load_cuts(cutsf)
    os_ = RegionOracle(geo, cuts=cuts, mode='slack', tol=1e-7)
    inc_W = []
    slacks = {}
    nan = 0
    for (i, j) in inc_I:
        E = geo.elig[S[i]] & geo.elig[S[j]]
        v = os_.value(E)
        if np.isnan(v):
            nan += 1
        slacks[(i, j)] = v
        if v < -1e-7:
            inc_W.append((i, j))
    adj = [set() for _ in range(n)]
    for i, j in inc_W:
        adj[i].add(j)
        adj[j].add(i)
    cl = max_clique(adj, n)
    # same clique computation with looser / stricter thresholds (robustness)
    alt = {}
    for thr in (1e-5, 1e-6, 1e-8, 0.0):
        A2 = [set() for _ in range(n)]
        for (i, j), v in slacks.items():
            if v < -thr:
                A2[i].add(j)
                A2[j].add(i)
        alt[str(thr)] = {'n_incompat_W': int(sum(len(a) for a in A2) // 2), 'max_clique': len(max_clique(A2, n))}
    # clique number of the I/3 incompatibility graph (sanity: should be >= 7 if a 7-clique exists at I/3)
    AI = [set() for _ in range(n)]
    for i, j in inc_I:
        AI[i].add(j)
        AI[j].add(i)
    clI = max_clique(AI, n)
    finite = [v for v in slacks.values() if np.isfinite(v)]
    near = sorted([v for v in finite if abs(v) < 1e-4])
    # compare with the track's stored pair list (word ids + value)
    tr = json.load(open(D + '/pairs_region_support.json'))
    tr_set = {(min(a, b), max(a, b)) for a, b, _ in tr}
    my_I = {(S[i], S[j]) for i, j in inc_I}
    tr_inc_W = {(min(a, b), max(a, b)) for a, b, v in tr if v < -1e-7}
    my_inc_W = {(S[i], S[j]) for i, j in inc_W}
    res = {'n_support': n, 'pairs_total': n * (n - 1) // 2, 'n_incompat_I': len(inc_I),
           'n_incompat_W': len(inc_W), 'max_clique_W': len(cl), 'clique_W_words': [S[i] for i in cl],
           'max_clique_I': len(clI), 'clique_I_words': [S[i] for i in clI],
           'threshold_variants': alt, 'nan_slack': nan, 'cuts': len(cuts),
           'n_slack_within_1e-4_of_0': len(near), 'slack_near0_sample': near[:10],
           'track_pairs_listed': len(tr), 'same_I_pair_set_as_track': my_I == tr_set,
           'I_pairs_only_mine': len(my_I - tr_set), 'I_pairs_only_track': len(tr_set - my_I),
           'track_incompat_W_count(v<-1e-7)': len(tr_inc_W),
           'W_incompat_only_mine': len(my_inc_W - tr_inc_W), 'W_incompat_only_track': len(tr_inc_W - my_inc_W),
           'time_I': round(t1, 1), 'time_total': round(time.time() - t0, 1),
           'oracle_calls_I': o0.calls, 'oracle_calls_W': os_.calls}
    json.dump(res, open(outf, 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
