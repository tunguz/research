#!/usr/bin/env python3
"""Verifier C5: own column generation with EXHAUSTIVE pricing over supp(mu)
(apriori BFS over feasible word sets inside the support of the current LP
duals, own HiGHS cutting-plane oracle).  Columns are maximal word sets W(E)
of feasible generator sets E.  When the exhaustive pricing finds no feasible
set of dual weight > 1 the run has converged: the restricted LP value is then
both an upper bound (feasible columns) and a Farley lower bound
(sum(mu)/max(1,U) with U <= 1).  Start: explicit POVM pool (ub_pool.py) plus
singleton-word columns for uncovered words.
Usage: ub_cg2.py OUT.jsonl BUDGET_S idx,idx,... [more]"""
import os
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import json
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import myoracle as MO
import ub_pool as UP


def wordset(elig, E, nw):
    W = 0
    for i in range(nw):
        if elig[i] & E == E:
            W |= 1 << i
    return W


def heavy_sets(C, mu, cap_nodes=300000, thr=1 + 1e-7, keep=60):
    S = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    val = [mu[s] for s in S]
    level = {}
    heavy = []
    U = 0.0
    nodes = 0
    for j in range(len(S)):
        E = C.elig[S[j]]
        nodes += 1
        if C.decide(E):
            level[(j,)] = E
            U = max(U, val[j])
            if val[j] > thr:
                heavy.append((val[j], E))
    exhaustive = True
    while level:
        new = {}
        for T in sorted(level):
            ET = level[T]
            wT = sum(val[t] for t in T)
            for j in range(T[-1] + 1, len(S)):
                cand = T + (j,)
                if any(cand[:q] + cand[q + 1:] not in level for q in range(len(cand) - 1)):
                    continue
                nodes += 1
                if nodes > cap_nodes:
                    exhaustive = False
                    break
                E = ET & C.elig[S[j]]
                if C.decide(E):
                    new[cand] = E
                    w = wT + val[j]
                    U = max(U, w)
                    if w > thr:
                        heavy.append((w, E))
            if not exhaustive:
                break
        if not exhaustive:
            break
        level = new
    heavy.sort(key=lambda z: -z[0])
    return U, heavy[:keep], exhaustive, nodes, len(S)


def run(idx, budget_s=300):
    t0 = time.time()
    C, nw, hit, contains = UP.build(idx)
    cols = UP.pool_columns(C, hit, contains)
    elig = C.elig
    cov = 0
    for m in cols:
        cov |= m
    for w in range(nw):
        if not (cov >> w) & 1 and C.decide(elig[w]):
            W = wordset(elig, elig[w], nw)
            cols[W] = ('S', w)
            cov |= W
    masks = list(cols)
    v, x, duals, A = UP.cover_lp(masks, nw)
    hist = [(0, v, len(masks))]
    status = 'budget'
    lb_best = 0.0
    it = 0
    while time.time() - t0 < budget_s:
        it += 1
        mu = np.maximum(duals, 0)
        U, heavy, exh, nodes, ns = heavy_sets(C, mu)
        if exh:
            lb_best = max(lb_best, float(mu.sum() / max(1.0, U)))
        added = 0
        for w, E in heavy:
            W = wordset(elig, E, nw)
            if W not in cols:
                cols[W] = ('P', it)
                added += 1
        hist.append((it, v, len(masks), round(U, 6), exh, nodes, ns, added, round(time.time() - t0, 1)))
        if exh and U <= 1 + 1e-7:
            status = 'converged'
            break
        if added == 0:
            status = 'stalled (pricing not exhaustive)' if not exh else 'stalled'
            break
        masks = list(cols)
        v, x, duals, A = UP.cover_lp(masks, nw)
    return {'idx': idx, 'ub_restricted_lp': v, 'farley_lb_own': lb_best, 'status': status, 'iters': it,
            'n_cols': len(cols), 'hist': hist[-5:], 'oracle': C.stats, 'time': time.time() - t0}


def worker(arg):
    return run(*arg)


if __name__ == '__main__':
    out = sys.argv[1]
    budget = float(sys.argv[2])
    cfgs = [[int(z) for z in a.split(',')] for a in sys.argv[3:]]
    from multiprocessing import Pool
    with open(out, 'a') as f, Pool(2) as P:
        for r in P.imap_unordered(worker, [(c, budget) for c in cfgs]):
            f.write(json.dumps(r, default=float) + '\n')
            f.flush()
            print(r['idx'], 'UB(restricted LP) %.6f' % r['ub_restricted_lp'], 'own Farley LB %.6f' % r['farley_lb_own'],
                  r['status'], 'iters', r['iters'], 'cols', r['n_cols'], 'last', r['hist'][-1], '%.0fs' % r['time'], flush=True)
