#!/usr/bin/env python3
"""Max-weight check by pairwise compatibility + clique branch and bound
(verifier N3; independent of the track's best-first and round one's DFS).

1. For every pair of words in supp(mu): is {w, w'} excludable by one POVM at
   G = I?  Lines hitting both words are perp(a, a'), a in w, a' in w'; plus
   PSD(a^perp) for shared rays.  Decided by (a) a feasibility solve and (b) a
   separating functional with margin; anything ambiguous is treated as
   COMPATIBLE (keeps the bound valid).
2. A feasible T is pairwise compatible, so max mu(T) <= max-weight clique.
   DFS over cliques (weights descending) with the bound
   cur + sum(candidates) and a greedy-colouring bound; every clique node of
   size >= 3 is tested for I in C(T) with the full generator set (feasible
   sets are downward closed, so an infeasible node is pruned).
Reports the largest weight of a FEASIBLE set found and whether any feasible
set exceeds 1 + tol.  NUMERICAL.  Usage: clique_bb.py mu.json out.json
"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy.optimize import linprog
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402
from milp_price import Pricer, hv  # noqa: E402

IV = hv(np.eye(3))


def conic_test(P, C, Ls, Ps):
    """returns (status, value): 'feas' / 'infeas' / 'amb'."""
    if not Ls and not Ps:
        return 'infeas', None
    if not Ps:
        A = P.Lv[:, Ls]
        lp = linprog(np.zeros(len(Ls)), A_eq=A, b_eq=IV, bounds=[(0, None)] * len(Ls), method='highs')
        if lp.status == 0:
            r = np.linalg.norm(A @ lp.x - IV)
            if r < 1e-8:
                return 'feas', r
        # separating functional: max d s.t. <Y, vv> >= d, tr Y = -1, |Y_k| <= 10
        # Y in hv coords with weights (1,1,1,2,...): tr(Y M) = sum DW * y * m
        DW = np.array([1, 1, 1, 2, 2, 2, 2, 2, 2.])
        # variables y (9), d ; maximize d
        Aub = np.hstack([-(P.Lv[:, Ls].T * DW), np.ones((len(Ls), 1))])
        bub = np.zeros(len(Ls))
        Aeq = np.hstack([IV * DW, [0]])[None, :]
        sep = linprog(np.r_[np.zeros(9), -1], A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=[-1],
                      bounds=[(-10, 10)] * 9 + [(None, 1)], method='highs')
        if sep.status == 0 and -sep.fun > 1e-7:
            return 'infeas', -sep.fun
        return 'amb', None
    # with planes: residual SDP and separating SDP
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    terms = []
    if Ls:
        terms.append(sum(c[q] * np.outer(C.linef[g], C.linef[g].conj()) for q, g in enumerate(Ls)))
    for X, a in zip(Xs, Ps):
        terms.append(P.U[a] @ X @ P.U[a].conj().T)
    R = sum(terms) - np.eye(3)
    t = cp.Variable()
    prob = cp.Problem(cp.Minimize(t), [X >> 0 for X in Xs] +
                      [cp.norm(cp.hstack([cp.real(cp.vec(R)), cp.imag(cp.vec(R))]), 2) <= t])
    prob.solve(solver='CLARABEL')
    if prob.value is not None and prob.value < 1e-8:
        return 'feas', float(prob.value)
    Y = cp.Variable((3, 3), hermitian=True)
    d = cp.Variable()
    cons = [cp.real(cp.trace(Y)) == -1, cp.abs(Y) <= 10, d <= 1]
    for g in Ls:
        v = C.linef[g]
        cons.append(cp.real(v.conj() @ Y @ v) >= d)
    for a in Ps:
        U = P.U[a]
        cons.append(U.conj().T @ Y @ U - d * np.eye(2) >> 0)
    p2 = cp.Problem(cp.Maximize(d), cons)
    p2.solve(solver='CLARABEL')
    if p2.value is not None and p2.value > 1e-7:
        return 'infeas', float(p2.value)
    return 'amb', None


def gens(P, T):
    Ls = [g for g in range(P.nl) if all(w in P.hitL[g] for w in T)]
    Ps = [a for a in range(P.nd) if all(w in P.hitP[a] for w in T)]
    return Ls, Ps


if __name__ == '__main__':
    mup, outp = sys.argv[1], sys.argv[2]
    tol = 1e-6
    d = json.load(open(mup))
    mu = np.array(d['final_mu'] if 'final_mu' in d else d['mu'])
    C = geom.Config([10, 11, 12, 14, 16, 19])
    P = Pricer(C, 8)
    supp = [i for i in np.argsort(-mu) if mu[i] > 1e-12]
    n = len(supp)
    t0 = time.time()
    comp = np.zeros((n, n), bool)
    stats = {'feas': 0, 'infeas': 0, 'amb': 0}
    single_ok = []
    for i in range(n):
        st, _ = conic_test(P, C, *gens(P, [supp[i]]))
        single_ok.append(st)
    for i, j in itertools.combinations(range(n), 2):
        st, _ = conic_test(P, C, *gens(P, [supp[i], supp[j]]))
        stats[st] += 1
        comp[i, j] = comp[j, i] = (st != 'infeas')
    tpairs = time.time() - t0
    print(json.dumps({'n': n, 'pair_stats': stats, 'single': {s: single_ok.count(s) for s in set(single_ok)},
                      't': round(tpairs, 1)}), flush=True)
    w = mu[supp]
    # DFS over cliques
    best = {'w': 0.0, 'T': []}
    over = []
    nodes = [0]
    nconic = [0]
    feas_cache = {}

    def feasible(S):
        key = tuple(sorted(S))
        if key not in feas_cache:
            nconic[0] += 1
            st, _ = conic_test(P, C, *gens(P, [supp[k] for k in key]))
            feas_cache[key] = (st != 'infeas')
        return feas_cache[key]

    def color_bound(cands):
        # greedy colouring of the candidate set in the COMPATIBILITY graph: a clique
        # takes at most one vertex per colour class (independent set) -> sum of max weights
        classes = []
        for k in cands:
            for cl in classes:
                if not any(comp[k, q] for q in cl):
                    cl.append(k)
                    break
            else:
                classes.append([k])
        return sum(max(w[q] for q in cl) for cl in classes)

    def dfs(cur, curw, cands):
        nodes[0] += 1
        if curw > best['w'] + 1e-12:
            best['w'] = curw
            best['T'] = [int(supp[k]) for k in cur]
        if curw > 1 + tol:
            over.append(([int(supp[k]) for k in cur], curw))
            return
        if not cands:
            return
        if curw + sum(w[k] for k in cands) <= 1 + tol:
            return
        if curw + color_bound(cands) <= 1 + tol:
            return
        for idx, k in enumerate(cands):
            rest = cands[idx + 1:]
            if curw + w[k] + sum(w[q] for q in rest) <= 1 + tol and curw + w[k] <= 1 + tol:
                # even taking k and all later candidates cannot exceed 1+tol
                pass
            newc = [q for q in rest if comp[k, q]]
            S = cur + [k]
            if len(S) >= 3 and not feasible(S):
                continue
            dfs(S, curw + w[k], newc)
            if len(over) > 20:
                return

    dfs([], 0.0, list(range(n)))
    out = {'n_support': n, 'pair_stats': stats, 'pairs_time': round(tpairs, 1),
           'single_status': {s: single_ok.count(s) for s in set(single_ok)},
           'max_feasible_weight_found': float(best['w']), 'best_T': best['T'],
           'heavier_than_1_found': bool(over), 'over_examples': over[:5],
           'nodes': nodes[0], 'conic_tests': nconic[0], 'time': round(time.time() - t0, 1),
           'tol': tol, 'label': 'numerical',
           'note': 'ambiguous pairs/sets treated as compatible/feasible'}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps(out))
