#!/usr/bin/env python3
"""Verifier N5: own ROBUST column generation over (an outer approximation of) W.
W'' = Gell-Mann box of W (own support SOCPs, +1e-7 margin) intersected with exact
word constraints K(w) added lazily whenever the witness G of a heavy column is not
in W.  Any column set is allowed in the LP; the bound reported is the Farley bound
sum(mu)/max(1,U) of an EXACT pricing round over W'' (U >= max mu(T) over all T
excludable at some G in W'' ⊇ W).  Seeds: own CG columns at G = I.  NUMERICAL."""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import n5lib as N


def robust(lib, idx, seconds, log):
    t0 = time.time()
    cfg = N.Cfg(N.library_alice(lib, idx))
    T = 44 // len(idx)
    resI = N.cg_fixed(cfg, np.eye(3), seconds=300)
    ctI = resI.pop('ct'); colsI = resI.pop('cols')
    print('seed CG at I', json.dumps(resI), file=log, flush=True)
    # own W supports (all words)
    sups = N.W_supports(cfg)
    stat = [s[0] for s in sups]
    vals = [s[1] for s in sups]
    print('W supports', stat, vals, file=log, flush=True)
    L = N.gellmann()
    box = [(L[k], -vals[2 * k + 1] - 1e-7, vals[2 * k] + 1e-7) for k in range(8)]
    stI, _, _ = N.W_problem(cfg)
    ct = N.ConeTest(cfg, G=None, box=box, Swords=[])
    nw = cfg.nw
    cols = N.maximal([1 << i for i in range(nw)] + list(colsI))
    hist = []
    best_bound = 0.0
    complete = False
    ncuts = 0
    tstart = time.time()
    while time.time() - tstart < seconds:
        val, mu = N.lp_cover_dual(cols, nw)
        best, bE, U, nodes, exact, extra = N.price(cfg, mu, ct, node_budget=10 ** 6, deadline=tstart + seconds)
        lb = float(mu.sum() / max(1.0, U))
        if exact:
            best_bound = max(best_bound, lb)
        rec = dict(lp=val, best=best, U=U, exact=exact, nodes=nodes, lb=lb, best_bound=best_bound, nS=len(ct.S),
                   ncuts=ncuts, ncols=len(cols), nsolve=ct.nsolve, bad=ct.bad_status, t=round(time.time() - t0, 1))
        hist.append(rec)
        print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            best_bound = max(best_bound, val)
            break
        if bE is None or best <= 1 + 1e-7:
            break
        dd, Gw, st = ct.dist(bE, want_G=True)
        Gw = (Gw + Gw.conj().T) / 2
        Gw = Gw / np.trace(Gw).real
        viol = []
        for w in range(nw):
            if w in ct.S:
                continue
            d = N.word_dist(cfg, Gw, w)
            if d is None or d > 1e-7:
                viol.append((-(d if d is not None else 1.0), w))
        if viol:
            viol.sort()
            ct.S = list(ct.S) + [w for _, w in viol[:30]]
            ct.cache = {}
            ncuts += 1
            continue
        cols = N.maximal(cols + [N.closure(cfg, bE)])
    return dict(lib=lib, idx=idx, T=T, cover_at_I=resI['value'], cover_at_I_complete=resI['complete'],
                W_support_status=stat, W_supports=vals, robust_complete=complete, robust_bound_all_W=best_bound,
                n_lazy_cuts=ncuts, n_words_in_Wpp=len(ct.S), iters=len(hist), hist_tail=hist[-3:],
                bad_solver_status=ct.bad_status, time=round(time.time() - t0, 1))


if __name__ == '__main__':
    jobs = [('e57', [0, 10, 13, 18, 21]), ('real2', [0, 22, 23, 24, 25])]
    if len(sys.argv) > 1:
        jobs = [j for j in jobs if j[0] == sys.argv[1]]
    log = open(os.path.join(HERE, 'run_robust.log'), 'a')
    for lib, idx in jobs:
        print('START', lib, idx, file=log, flush=True)
        r = robust(lib, idx, 900, log)
        with open(os.path.join(HERE, 'robust_results.jsonl'), 'a') as f:
            f.write(json.dumps(r) + '\n')
        print('DONE', json.dumps(r), file=log, flush=True)
