#!/usr/bin/env python3
"""Column generation (all Bob POVMs, fixed G, default G = I) with Farley
bounds, driven by complete best-first pricing (core.Engine.price).

At iteration k: restricted master LP over the current columns -> dual mu
(symmetrised over the 36 word permutations); cutoff = sum(mu)/target.
Pricing either proves  max_T mu(T) <= cutoff  over ALL POVM-feasible T
(complete; Farley bound sum(mu)/cutoff >= target, VALID for any mu >= 0),
or returns feasible sets with mu(T) > cutoff, which are added (with their
symmetric images) as columns.  Every complete pricing also gives the
Farley bound sum(mu)/max(1, maxT mu(T)).
Usage: cg_e1.py OUT.json [target] [minutes] [ncols]
"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core  # noqa: E402


def lp_dual(cols, nb):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    A = lil_matrix((nb, len(cols)))
    for j, m in enumerate(cols):
        for w in core.bits(m):
            A[w, j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu, res.x


def maximal(masks):
    ms = sorted(set(m for m in masks if m), key=lambda m: -m.bit_count())
    out = []
    for m in ms:
        if not any((m | o) == o for o in out):
            out.append(m)
    return out


def symmetrize(eng, mu):
    acc = np.zeros_like(mu)
    perms = eng.wperms if eng.wperms else [list(range(eng.nb))]
    for wp in perms:
        acc += mu[np.array(wp)]
    return acc / len(perms)


def run(out, target=7.05, minutes=200, ncols=40, G=None, log=sys.stdout, init_cols=None, price_tl=3600):
    eng = core.Engine(G=G)
    nb = eng.nb
    t0 = time.time()
    cols = [1 << w for w in range(nb)]
    if init_cols:
        cols += list(init_cols)
    cols = maximal(cols)
    hist = []
    best = {'farley': 0.0}
    it = 0
    while time.time() - t0 < minutes * 60:
        val, mu, x = lp_dual(cols, nb)
        mus = symmetrize(eng, mu)
        tot = float(mus.sum())
        cutoff = tot / target
        r = eng.price(mus, cutoff, ncols=ncols, time_limit=price_tl, verbose=20000, log=log)
        rec = {'iter': it, 'lp': float(val), 'sum_mu': tot, 'ncols': len(cols), 'cutoff': cutoff,
               'max': r['max'], 'U': r['U'], 'complete': r['complete'], 'nodes': r['nodes'],
               'nfound': len(r['found']), 'undecided': r['undecided'], 'sdps': eng.nsdp, 'certs': len(eng.certs),
               'price_time': round(r['time'], 1), 'time': round(time.time() - t0, 1)}
        if r['complete']:
            fb = tot / max(1.0, r['U'])
            rec['farley'] = fb
            if fb > best['farley']:
                best = {'farley': fb, 'iter': it, 'mu': mus.tolist(), 'U': r['U'], 'lp': float(val),
                        'cutoff': cutoff, 'max': r['max']}
        hist.append(rec)
        print(json.dumps(rec), file=log, flush=True)
        if r['complete'] and r['max'] is None:
            print('TARGET REACHED: no feasible T with mu(T) > %.6f; Farley bound >= %.4f' % (cutoff, tot / cutoff),
                  file=log, flush=True)
            break
        if r['complete'] and r['max'] is not None and r['max'] <= 1 + 1e-7:
            print('CONVERGED: LP = %.6f' % val, file=log, flush=True)
            break
        new = [T for (k, T, E, st) in r['found']]
        if not new:
            print('STOP: pricing incomplete and no new column found', file=log, flush=True)
            break
        imgs = []
        for T in new:
            for wp in eng.wperms:
                imgs.append(eng.apply_wperm(T, wp))
            imgs.append(T)
        cols = maximal(cols + imgs)
        it += 1
        json.dump({'hist': hist, 'best': best, 'cols': [hex(c) for c in cols]}, open(out, 'w'))
    json.dump({'hist': hist, 'best': best, 'cols': [hex(c) for c in cols]}, open(out, 'w'))
    return best


if __name__ == '__main__':
    out = sys.argv[1]
    target = float(sys.argv[2]) if len(sys.argv) > 2 else 7.05
    minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 200
    ncols = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    ptl = float(sys.argv[5]) if len(sys.argv) > 5 else 3600
    run(out, target, minutes, ncols, price_tl=ptl)
