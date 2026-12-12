#!/usr/bin/env python3
"""Verifier C5: independent UPPER bound on the fractional cover at G = I by
own column generation: structured explicit POVM pool (ub_pool.py) + randomized
greedy pricing with the own HiGHS cutting-plane oracle (myoracle.decide):
words are added in (perturbed) decreasing dual order while the generator set
stays feasible; the column is the maximal word set W(E) of the final
generator set E.  Restricted covering LP by HiGHS.  The restricted LP value is
an upper bound on the fractional cover provided every column is feasible
(numerically, per myoracle: no separator with margin 1e-7).
Usage: ub_cg.py OUT.jsonl BUDGET_S idx,idx,...  [more]"""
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


def run(idx, budget_s=240, seed=1, restarts=60):
    t0 = time.time()
    C, nw, hit, contains = UP.build(idx)
    cols = UP.pool_columns(C, hit, contains)
    elig = C.elig
    cov = 0
    for m in cols:
        cov |= m
    n_patch = 0
    for w in range(nw):
        if not (cov >> w) & 1:
            E = elig[w]
            if C.decide(E):
                W = 0
                for i in range(nw):
                    if elig[i] & E == E:
                        W |= 1 << i
                cols[W] = ('S', w)
                cov |= W
                n_patch += 1
    masks = list(cols)
    v, x, duals, A = UP.cover_lp(masks, nw)
    hist = [(0, v, len(masks), 0, round(time.time() - t0, 1))]
    rng = np.random.default_rng(seed)
    ALL = 0
    for e in elig:
        ALL |= e
    it = 0
    while time.time() - t0 < budget_s:
        it += 1
        mu = np.maximum(duals, 0)
        pos = [int(i) for i in np.nonzero(mu > 1e-9)[0]]
        added = 0
        best_w = 0
        for r in range(restarts):
            pert = mu[pos] * (1 + (0.5 if r else 0.0) * rng.random(len(pos)))
            order = [pos[i] for i in np.argsort(-pert)]
            E = ALL
            for w in order:
                E2 = E & elig[w]
                if E2 == E:
                    continue
                if C.decide(E2):
                    E = E2
            W = 0
            wt = 0.0
            for i in range(nw):
                if elig[i] & E == E:
                    W |= 1 << i
                    wt += mu[i]
            best_w = max(best_w, wt)
            if wt > 1 + 1e-7 and W not in cols:
                cols[W] = ('G', it)
                added += 1
            if time.time() - t0 > budget_s:
                break
        masks = list(cols)
        v, x, duals, A = UP.cover_lp(masks, nw)
        hist.append((it, v, len(masks), added, round(best_w, 4), round(time.time() - t0, 1)))
        if added == 0:
            break
    rec = {'idx': idx, 'n_patch_cols': n_patch, 'ub_final': v, 'n_cols': len(masks), 'iters': it, 'hist': hist[-6:],
           'last_best_greedy_weight': best_w, 'oracle': C.stats, 'time': time.time() - t0,
           'stopped': 'no improving column found by greedy pricing' if hist[-1][3] == 0 else 'time budget'}
    return rec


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
            print(r['idx'], 'ub_final %.4f' % r['ub_final'], 'cols', r['n_cols'], 'iters', r['iters'], r['stopped'],
                  'last', r['hist'][-1], '%.0fs' % r['time'], flush=True)
