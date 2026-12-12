#!/usr/bin/env python3
"""Independent check of a stored fixed-state result (claim F2-4) with indep_geom only.
Upper bound: LP and MILP over the track's stored columns; every column in the LP
support and the MILP cover is re-checked for feasibility at G.
Lower bound: Farley bound sum(mu)/U for the stored dual mu, where U = max mu(T)
over feasible word sets T is recomputed by an independent depth-first branch and
bound: pairwise compatibilities first (one SDP per pair of support words), then
SDP checks only for sets of size >= 3 that are pairwise compatible.  Pruning uses
monotonicity (a superset of an infeasible set is infeasible).  A pair or set is
called feasible if its distance to G is <= TOL (default 1e-6, more permissive than
the track's 1e-7, so U can only come out larger).  Stops after MINUTES with a
valid upper bound on U (current best or the largest open bound).  Numerical.
Usage: check_dual_indep.py TAG OUT.json [MINUTES] [TOL]"""
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_geom import Geo, hmat  # noqa: E402

SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data'


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


if __name__ == '__main__':
    tag, out = sys.argv[1], sys.argv[2]
    minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 6
    tol = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-6
    t0 = time.time()
    g = Geo()
    fpath = tag if tag.endswith('.json') else os.path.join(SRC, 'fixed_%s.json' % tag)
    d = json.load(open(fpath))
    G = hmat(d['G_hvec'])
    G = G / np.trace(G).real
    cols = [int(h, 16) for h in d['cols']]
    nw = 2187
    rows, cs = [], []
    for j, c in enumerate(cols):
        b = bits(c)
        rows += b
        cs += [j] * len(b)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cs)), shape=(nw, len(cols)))
    lp = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    supp = [j for j in range(len(cols)) if lp.x[j] > 1e-9]
    mi = milp(np.ones(len(cols)), constraints=LinearConstraint(A, lb=np.ones(nw), ub=np.inf),
              integrality=np.ones(len(cols)), bounds=Bounds(0, 1), options={'time_limit': 60})
    isupp = [j for j in range(len(cols)) if mi.x is not None and mi.x[j] > 0.5]
    colres = {}
    for j in sorted(set(supp) | set(isupp)):
        r = g.dist(bits(cols[j]), G)
        colres[str(j)] = {'size': len(bits(cols[j])), 'd': r['d']}
    max_col_d = max(v['d'] for v in colres.values())
    print('%s: LP over stored cols %.6f (support %d), MILP %s (%d cols), max dist of checked cols %.2e  %.0fs' % (
        tag, lp.fun, len(supp), mi.fun, len(isupp), max_col_d, time.time() - t0), flush=True)
    mu = {int(k): v for k, v in d['mu'].items() if v > 1e-12}
    words = sorted(mu, key=lambda w: -mu[w])
    n = len(words)
    compat = {w: set() for w in words}
    npairs_border = 0
    for u, v in itertools.combinations(words, 2):
        r = g.dist([u, v], G)
        if r['d'] <= tol:
            compat[u].add(v)
            compat[v].add(u)
        elif r['d'] < 1e-4:
            npairs_border += 1
    print('pairs %d, compatible %d, borderline (tol<d<1e-4) %d  %.0fs' % (
        n * (n - 1) // 2, sum(len(s) for s in compat.values()) // 2, npairs_border, time.time() - t0), flush=True)
    cache = {}
    sdp = [0]

    def feasible(T):
        key = tuple(sorted(T))
        if key not in cache:
            sdp[0] += 1
            cache[key] = g.dist(list(key), G)['d'] <= tol
        return cache[key]

    best = [max(mu.values()), [words[0]]]
    open_bound = [0.0]
    stopped = [False]
    deadline = t0 + minutes * 60
    pos = {w: i for i, w in enumerate(words)}

    def dfs(T, wT, cand):
        # cand: words after the last element of T, compatible with all of T
        if time.time() > deadline:
            stopped[0] = True
            open_bound[0] = max(open_bound[0], wT + sum(mu[x] for x in cand))
            return
        for i, w in enumerate(cand):
            rest = cand[i:]
            if wT + sum(mu[x] for x in rest) <= best[0] + 1e-12:
                return
            T2 = T + [w]
            if len(T2) >= 3 and not feasible(T2):
                continue
            w2 = wT + mu[w]
            if w2 > best[0]:
                best[0], best[1] = w2, list(T2)
            cand2 = [x for x in cand[i + 1:] if x in compat[w]]
            if cand2:
                dfs(T2, w2, cand2)
            if stopped[0]:
                open_bound[0] = max(open_bound[0], wT + sum(mu[x] for x in cand[i + 1:]))
                return

    dfs([], 0.0, words)
    U = max(best[0], open_bound[0]) if stopped[0] else best[0]
    lb = sum(mu.values()) / max(1.0, U)
    res = {'label': 'numerical (independent CVXPY/Clarabel oracle, independent branch and bound)', 'tag': tag,
           'G_hvec': d['G_hvec'], 'tol': tol, 'lp_over_stored_cols': lp.fun, 'milp': mi.fun,
           'milp_cols': len(isupp), 'max_dist_checked_cols': max_col_d, 'n_checked_cols': len(colres),
           'dual_sum': sum(mu.values()), 'dual_support': n, 'borderline_pairs': npairs_border,
           'pricing_complete': not stopped[0], 'max_mu_T_found': best[0], 'best_T': best[1],
           'U_upper': U, 'farley_lb_indep': lb, 'sdp_calls_sets_ge3': sdp[0], 'time': round(time.time() - t0, 1)}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res), flush=True)
