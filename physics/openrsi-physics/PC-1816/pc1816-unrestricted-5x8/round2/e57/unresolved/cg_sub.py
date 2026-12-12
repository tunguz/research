#!/usr/bin/env python3
"""Fractional cover by Bob POVMs (G = I) of a word subset W0 (a union of word
orbits), by column generation with COMPLETE best-first pricing restricted to
the support of the dual.  The fractional cover of W0 is a lower bound on the
fractional cover of all 729 words.  Every complete pricing gives the Farley
bound sum(mu)/max(1, max_T mu(T)), valid for the full problem.
Numerical (HiGHS LP, Clarabel SOCP certificates).
Usage: cg_sub.py OUT.json orbits(comma) [minutes] [ncols]"""
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core  # noqa: E402
from cg_e1 import lp_dual, maximal  # noqa: E402


def run(out, orbits, minutes=60, ncols=200, log=sys.stdout, price_tl=1800, init_global=None):
    eng = core.Engine()
    nb = eng.nb
    W0 = 0
    for o in orbits:
        W0 |= eng.orbmask[o]
    words = core.bits(W0)
    pos = {w: i for i, w in enumerate(words)}
    n0 = len(words)

    def to_local(T):
        r = 0
        for w in core.bits(T & W0):
            r |= 1 << pos[w]
        return r
    t0 = time.time()
    cols = [1 << i for i in range(n0)]
    if init_global:
        cols = maximal(cols + [to_local(T) for T in init_global])
    hist = []
    best = {'farley': 0.0}
    it = 0
    perms = [np.array(p) for p in eng.wperms]
    while time.time() - t0 < minutes * 60:
        val, mu_loc, x = lp_dual(cols, n0)
        mu = np.zeros(nb)
        mu[words] = mu_loc
        acc = np.zeros(nb)
        for p in perms:
            acc += mu[p]
        mu = acc / len(perms)
        tot = float(mu.sum())
        r = eng.price(mu, 1.0 + 1e-9, ncols=ncols, time_limit=price_tl, verbose=50000, log=log)
        rec = {'iter': it, 'lp': float(val), 'sum_mu': tot, 'ncols': len(cols), 'max': r['max'], 'U': r['U'],
               'complete': r['complete'], 'nodes': r['nodes'], 'nfound': len(r['found']), 'sdps': eng.nsdp,
               'price_time': round(r['time'], 1), 'time': round(time.time() - t0, 1)}
        if r['complete']:
            fb = tot / max(1.0, r['U'])
            rec['farley'] = fb
            if fb > best['farley']:
                best = {'farley': fb, 'iter': it, 'mu': mu.tolist(), 'U': r['U'], 'lp': float(val)}
        hist.append(rec)
        print(json.dumps(rec), file=log, flush=True)
        if r['complete'] and r['max'] is None:
            print('CONVERGED: no column with mu(T) > 1; fractional cover of W0 = %.6f' % val, file=log, flush=True)
            best['converged_lp'] = float(val)
            break
        new = []
        for (k, T, E, st) in r['found']:
            Tf = eng.T_of(E)          # every word hit by all generators of E is excluded too
            for p in eng.wperms:
                new.append(to_local(eng.apply_wperm(Tf, p)))
            new.append(to_local(Tf))
        if not new:
            print('STOP: no new columns', file=log, flush=True)
            break
        cols = maximal(cols + new)
        it += 1
        json.dump({'orbits': list(orbits), 'n_words': n0, 'hist': hist, 'best': best}, open(out, 'w'))
    json.dump({'orbits': list(orbits), 'n_words': n0, 'hist': hist, 'best': best,
               'cols': [hex(c) for c in cols]}, open(out, 'w'))
    return best


if __name__ == '__main__':
    out = sys.argv[1]
    orbits = [int(t) for t in sys.argv[2].split(',')]
    minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    ncols = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    run(out, orbits, minutes, ncols)
