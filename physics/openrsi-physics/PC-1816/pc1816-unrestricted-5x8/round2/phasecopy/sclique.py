#!/usr/bin/env python3
"""Fractional clique-cover bound at a fixed marginal G.

Any word set T excludable by one Bob setting is a clique of the pairwise
compatibility graph (feasibility is monotone).  Hence for a word pool P the
fractional clique-cover number of the compatibility graph on P is a lower
bound on the number of Bob settings at G (any cover of all words by feasible
sets covers P by cliques).  Pairs NOT proved incompatible are treated as
edges (conservative).  The dual weights mu (sum mu = bound, mu(K) <= 1 for
every clique K) are stored; with exact pairI/pairG certificates for every
non-edge used, the bound is exact: every clique is checked combinatorially
by the verifier (maximum-weight clique by exhaustive search).

Usage: sclique.py SEED A B [--point I | --wext TAG --index i] [--pool 120]
Writes certs/sclique_<tag>.json (kind sclique) when all non-edges certify.
"""
import argparse
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import cert_gen as CG  # noqa: E402
import clique_lb as CL  # noqa: E402
import qw  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def max_weight_clique(adj, w, nodes):
    """Exact max-weight clique (simple branch and bound; small graphs)."""
    best = [0.0, []]
    order = sorted(nodes, key=lambda v: -w[v])

    def rec(R, cand, wR):
        if wR > best[0] + 1e-12:
            best[0], best[1] = wR, list(R)
        if not cand:
            return
        if wR + sum(w[v] for v in cand) <= best[0] + 1e-12:
            return
        for i, v in enumerate(cand):
            rest = [u for u in cand[i + 1:] if u in adj[v]]
            rec(R + [v], rest, wR + w[v])
            if wR + sum(w[u] for u in cand[i + 1:]) <= best[0] + 1e-12:
                return

    rec([], order, 0.0)
    return best[0], best[1]


def frac_clique_cover(adj, nodes, max_iter=500):
    """min sum x_K s.t. every node covered, K cliques; column generation with
    exact max-weight-clique pricing.  Returns (value, mu, cliques)."""
    from scipy.optimize import linprog
    idx = {v: i for i, v in enumerate(nodes)}
    cols = [[v] for v in nodes]
    for it in range(max_iter):
        A = np.zeros((len(nodes), len(cols)))
        for j, K in enumerate(cols):
            for v in K:
                A[idx[v], j] = 1
        res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(len(nodes)), bounds=(0, None), method='highs')
        mu = np.maximum(-res.ineqlin.marginals, 0)
        w = {v: mu[idx[v]] for v in nodes}
        val, K = max_weight_clique(adj, w, nodes)
        if val <= 1 + 1e-9:
            return res.fun, w, cols
        cols.append(sorted(K))
    return None, None, cols


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--wext', default=None)
    ap.add_argument('--index', type=int, default=-1, help='point index in wpoints order (-1: I/3)')
    ap.add_argument('--pool', type=int, default=120)
    ap.add_argument('--tag', required=True)
    ap.add_argument('--rng', type=int, default=0)
    args = ap.parse_args()
    t0 = time.time()
    EC = CG.ExactClass(args.seed, (args.a, args.b))
    C = Config(EC.al)
    nb = len(C.words)
    if args.index < 0:
        P = np.eye(3, dtype=complex) / 3
        label = 'I/3'
    else:
        wx = json.load(open(os.path.join(CM.HERE, 'data', 'wext_%s.json' % args.wext)))
        pts = [np.array([[complex(*z) for z in row] for row in Q]) for Q in wx['points']]
        pts = [pts[0]] + [0.97 * Q + 0.03 * pts[0] for Q in pts[1:]]
        cen = sum(pts) / len(pts)
        pts = pts + [cen] + [(pts[0] + Q) / 2 for Q in pts[1:]]
        P = pts[args.index]
        label = 'point %d' % args.index
    Gx = CG.exact_point(P)
    Gf = np.array([[qw.to_c(t) for t in row] for row in Gx])
    orc = CL.PairOracle(C, 3 * Gf, 1e-7)
    rng = np.random.default_rng(args.rng)
    ngen = np.array([bin(e).count('1') for e in orc.elig])
    # pool: greedy anticliques' words plus hard words
    pool = []
    for t in range(30):
        key = ngen + rng.uniform(0, 1 + 2 * ngen.std(), nb)
        for w in CL.greedy(orc, np.argsort(key), 12, rng):
            if w not in pool:
                pool.append(w)
    for w in np.argsort(ngen + rng.uniform(0, 1, nb)):
        if len(pool) >= args.pool:
            break
        if int(w) not in pool:
            pool.append(int(w))
    adj = {v: set() for v in pool}
    for u, v in itertools.combinations(pool, 2):
        if orc.compatible(u, v):
            adj[u].add(v)
            adj[v].add(u)
    val, mu, cols = frac_clique_cover(adj, pool)
    print('numerical fractional clique cover', val, 'pool', len(pool), '%.0fs' % (time.time() - t0), flush=True)
    # certify non-edges inside the support of mu; uncertified ones become edges, recompute
    S = [v for v in pool if mu[v] > 1e-9]
    adjS = {v: set(u for u in adj[v] if u in S) for v in S}
    certs = []
    for u, v in itertools.combinations(sorted(S), 2):
        if v in adjS[u]:
            continue
        cert, info = CG.certify(EC, [], pair_words=(C.words[u], C.words[v]), Gx=Gx)
        if cert is None:
            adjS[u].add(v)
            adjS[v].add(u)
        else:
            certs.append(cert)
    val2, mu2, _ = frac_clique_cover(adjS, S)
    # exact rational weights: scale mu2 down so that every clique has weight <= 1 exactly
    from fractions import Fraction
    muq = {v: Fraction(mu2[v]).limit_denominator(10 ** 6) for v in S}
    mx, K = max_weight_clique(adjS, {v: float(muq[v]) for v in S}, S)
    scale = max(Fraction(1), Fraction(mx).limit_denominator(10 ** 6) * Fraction(1000001, 1000000))
    muq = {v: muq[v] / scale for v in S}
    total = sum(muq.values())
    out = {'kind': 'sclique', 'label': label, **CG.class_header(EC), 'G': CG.enc_herm(Gx),
           'pool': len(pool), 'numerical_bound': val, 'support': len(S), 'bound_after_certification': val2,
           'words': [list(map(int, C.words[v])) for v in sorted(S)], 'weights': [str(muq[v]) for v in sorted(S)],
           'weight_total': str(total), 'weight_total_float': float(total), 'pairs': certs,
           'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(CM.HERE, 'certs', 'sclique_%s.json' % args.tag), 'w'))
    print(json.dumps({k: out[k] for k in ('label', 'pool', 'numerical_bound', 'support', 'bound_after_certification',
                                          'weight_total_float', 'time')}))


if __name__ == '__main__':
    main()
