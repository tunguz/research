#!/usr/bin/env python3
"""Flagged near-I point (mubF6_s6:000|001|002|004|010|011, D210_t0.10): a lower bound on the
fractional cover from PAIRWISE incompatibility only, stronger than a clique.

If T is excludable by one Bob setting at G then every pair of words of T is jointly
excludable (C(T) is contained in C({w, s})).  So for any word set S and weights mu >= 0 on S
with mu(Q) <= 1 for every clique Q of the COMPATIBILITY graph H on S, mu/1 is dual feasible
for the cover LP restricted to S, and  fractional cover >= sum(mu).  The best such bound is
the LP  max 1.mu  s.t. mu(Q) <= 1 for all cliques Q of H  (fractional chromatic number of the
incompatibility graph), solved here by clique column generation (HiGHS LP + exact max-weight
clique by branch and bound).  Pair verdicts: pairnnls (NNLS + HiGHS-LP fallback, verified
margins); a pair counts as INCOMPATIBLE only with margin > 1e-9, otherwise as compatible
(conservative).  Numerical.  Usage: frac_flag.py [NCAND]
"""
import itertools
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairnnls as P  # noqa: E402

NAME = 'mubF6_s6:000|001|002|004|010|011'
POINT = 'D210_t0.10'
TOL = 1e-9


def max_weight_clique(V, adj, w):
    """Exact maximum-weight clique (branch and bound with weight-sum bound)."""
    V = sorted(V, key=lambda v: -w[v])
    best = [0.0, []]

    def rec(R, wR, Pset):
        if wR > best[0]:
            best[0], best[1] = wR, list(R)
        if not Pset:
            return
        if wR + sum(w[v] for v in Pset) <= best[0] + 1e-12:
            return
        for v in sorted(Pset, key=lambda u: -w[u]):
            if wR + sum(w[u] for u in Pset) <= best[0] + 1e-12:
                return
            rec(R + [v], wR + w[v], Pset & adj[v])
            Pset = Pset - {v}
    rec([], 0.0, set(V))
    return best[0], best[1]


def main():
    ncand = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    t0 = time.time()
    specs = P.load_specs()
    rec = [r for r in P.load_records() if r['name'] == NAME and r['point'] == POINT][0]
    B = P.bases_of(specs[NAME])
    m = len(B)
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = (G + G.conj().T) / 2
    G = G / np.trace(G).real
    g = P.hvec(G)
    nb = 3 ** m
    W = [P.word_of(i, m) for i in range(nb)]
    cache = {}

    def incompat(i, j):
        k = (min(i, j), max(i, j))
        if k in cache:
            return cache[k][0]
        lines, planes = P.pair_generators(B, W[i], W[j])
        d = P.dist_to_cone(g, lines, planes)
        if not d['margin'] > TOL and not d.get('inK'):
            d2 = P.lp_separator(g, lines, planes)
            if d2['margin'] > d['margin']:
                d = d2
        cache[k] = (bool(d['margin'] > TOL), float(d['margin']))
        return cache[k][0]

    flag = json.load(open(os.path.join(P.FAM, 'data', 'flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json')))
    S9 = [int(x) for x in flag['indep_set']]
    fl = json.load(open(os.path.join(P.FAM, 'data', 'flag_mubF6_s6_000-001-002-004-010-011_D210_t0.10.json')))
    S8 = [int(x) for x in fl['indep_set']]
    S6 = [int(x) for x in rec['indep_set']]
    # incompatibility counts of every word against the 9-set
    cnt = {}
    for w in range(nb):
        cnt[w] = sum(incompat(w, s) for s in S9 if s != w)
    print('%.0fs counts done; histogram' % (time.time() - t0), np.bincount(list(cnt.values())).tolist(), flush=True)
    base = list(dict.fromkeys(S9 + S8 + S6))
    rest = sorted([w for w in range(nb) if w not in base], key=lambda w: -cnt[w])
    S = base + rest[:max(0, ncand - len(base))]
    for i, j in itertools.combinations(S, 2):
        incompat(i, j)
    print('%.0fs pair graph on %d words done' % (time.time() - t0, len(S)), flush=True)
    comp_adj = {v: {u for u in S if u != v and not cache[(min(u, v), max(u, v))][0]} for v in S}
    inc_adj = {v: {u for u in S if u != v and cache[(min(u, v), max(u, v))][0]} for v in S}
    # max clique of the incompatibility graph on S
    wone = {v: 1.0 for v in S}
    omega, Qinc = max_weight_clique(S, inc_adj, wone)
    print('max incompatible clique on S:', omega, Qinc, flush=True)
    # fractional bound by clique column generation
    idx = {v: k for k, v in enumerate(S)}
    cliques = [[v] for v in S]
    # seed with greedy maximal cliques of H
    rng = np.random.default_rng(0)
    for _ in range(200):
        order = list(rng.permutation(S))
        Q = []
        for v in order:
            if all(u in comp_adj[v] for u in Q):
                Q.append(int(v))
        cliques.append(Q)
    hist = []
    for it in range(500):
        A = np.zeros((len(cliques), len(S)))
        for r_, Q in enumerate(cliques):
            for v in Q:
                A[r_, idx[v]] = 1
        res = linprog(-np.ones(len(S)), A_ub=A, b_ub=np.ones(len(cliques)), bounds=[(0, None)] * len(S), method='highs')
        mu = res.x
        val = -res.fun
        wv = {v: float(mu[idx[v]]) for v in S}
        best, Q = max_weight_clique(S, comp_adj, wv)
        lb = val / max(1.0, best)   # valid at every iteration (Farley-type scaling)
        hist.append((it, val, best, lb))
        if best <= 1 + 1e-9:
            break
        cliques.append(Q)
    out = {'name': NAME, 'point': POINT, 'eig': sorted(np.linalg.eigvalsh(G).tolist()), 'S': S, 'n_S': len(S),
           'incompat_pairs_on_S': sum(1 for i, j in itertools.combinations(S, 2) if cache[(min(i, j), max(i, j))][0]),
           'pairs_on_S': len(S) * (len(S) - 1) // 2,
           'max_incompatible_clique_on_S': int(omega), 'clique': Qinc,
           'clique_min_margin': min(cache[(min(i, j), max(i, j))][1] for i, j in itertools.combinations(Qinc, 2)),
           'fractional_lp_value': hist[-1][1], 'max_clique_weight_last': hist[-1][2],
           'fractional_lower_bound': max(h[3] for h in hist), 'lp_iterations': len(hist),
           'converged': hist[-1][2] <= 1 + 1e-9,
           'mu_support': {int(v): float(mu[idx[v]]) for v in S if mu[idx[v]] > 1e-9},
           'count_hist_vs_9set': np.bincount(list(cnt.values())).tolist(),
           'pair_tests': len(cache), 'seconds': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'frac_flag.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('S', 'mu_support')}), flush=True)


if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    main()
