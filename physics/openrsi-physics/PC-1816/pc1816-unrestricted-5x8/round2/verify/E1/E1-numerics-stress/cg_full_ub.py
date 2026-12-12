"""Attempt to reproduce an UPPER bound on the full fractional cover (729 words,
G = I) with archived, independently verified columns (round one's 49.5 came
from an unsaved restricted LP).  Columns: closures T_of(E) (all 729 words) of
the track's 297 converged W0 columns, all 36 images; per-orbit best-first
pricing seeds; then column-generation rounds with time-limited pricing
(core.Engine.price, ncols per round).  Every column in the final LP support is
re-decided by the independent oracle (indep.py) and the LP is re-solved over
verified columns only.  Numerical.  Usage: cg_full_ub.py [minutes] [price_tl]"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
sys.path.insert(0, TR)
import core  # noqa: E402
import indep  # noqa: E402


def lp(cols, nb):
    A = lil_matrix((nb, len(cols)))
    for j, m in enumerate(cols):
        for w in core.bits(m):
            A[w, j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    return res.fun, np.maximum(-res.ineqlin.marginals, 0), res.x


def maximal(masks):
    ms = sorted(set(m for m in masks if m), key=lambda m: -m.bit_count())
    out = []
    for m in ms:
        if not any((m | o) == o for o in out):
            out.append(m)
    return out


if __name__ == '__main__':
    minutes = float(sys.argv[1]) if len(sys.argv) > 1 else 10
    ptl = float(sys.argv[2]) if len(sys.argv) > 2 else 60
    t0 = time.time()
    eng = core.Engine()
    nb = eng.nb
    log = open('cg_full_ub.log', 'a')

    def say(*a):
        print(*a, flush=True)
        print(*a, file=log, flush=True)
    d = json.load(open(TR + '/cg_sub_02456.json'))
    W0 = []
    for o in d['orbits']:
        W0 += eng.orbits[o]
    W0 = sorted(W0)
    seed = []
    for h in d['cols']:
        T = 0
        for i in core.bits(int(h, 16)):
            T |= 1 << W0[i]
        Tf = eng.T_of(eng.E_of(T))
        for p in eng.wperms:
            seed.append(eng.apply_wperm(Tf, p))
    for oi, o in enumerate(eng.orbits):
        mu = np.zeros(nb); mu[o] = 1
        r = eng.price(mu, 0.5, ncols=5, time_limit=10)
        for (k, T, E, st) in r['found']:
            if st is True:
                Tf = eng.T_of(E)
                for p in eng.wperms:
                    seed.append(eng.apply_wperm(Tf, p))
    cols = maximal([1 << w for w in range(nb)] + seed)
    hist = []
    it = 0
    while True:
        val, mu, x = lp(cols, nb)
        hist.append({'iter': it, 'lp': val, 'ncols': len(cols), 'time': round(time.time() - t0, 1)})
        say(json.dumps(hist[-1]))
        json.dump({'hist': hist, 'cols': [hex(c) for c in cols]}, open('cg_full_ub.json', 'w'))
        if time.time() - t0 > minutes * 60:
            break
        acc = np.zeros(nb)
        for p in eng.wperms:
            acc += mu[np.array(p)]
        mu = acc / len(eng.wperms)
        r = eng.price(mu, 1.0 + 1e-6, ncols=300, time_limit=ptl)
        new = []
        for (k, T, E, st) in r['found']:
            if st is True:
                Tf = eng.T_of(E)
                for p in eng.wperms:
                    new.append(eng.apply_wperm(Tf, p))
        say('  pricing: max %s U %s complete %s nodes %d found %d' % (r['max'], r['U'], r['complete'], r['nodes'], len(r['found'])))
        if r['complete'] and r['max'] is None:
            say('  converged (complete pricing, no column > 1): full fractional cover = %.6f' % val)
            break
        if not new:
            break
        cols = maximal(cols + new)
        it += 1
    # independent verification of the support columns
    val, mu, x = lp(cols, nb)
    geo = indep.Geo(indep.alice_bases())
    assert [tuple(w) for w in geo.words] == [tuple(w) for w in eng.C.words]
    supp = [c for c, xv in zip(cols, x) if xv > 1e-9]
    bad = 0
    good = []
    for c in cols:
        if c.bit_count() == 1:
            good.append(c)
            continue
        if c not in supp:
            continue
        v, vv, info = geo.decide(geo.E_of(c))
        if v is True:
            good.append(c)
        else:
            bad += 1
            say('  support column NOT verified: size %d verdict %s info %s' % (c.bit_count(), v, info))
    # singletons: every word excludable at G = I (independent oracle)
    sing_bad = sum(1 for w in range(nb) if geo.decide(geo.E_of(1 << w))[0] is not True)
    v2, _, x2 = lp(good, nb)
    say('final: LP %.6f over %d cols; support %d (non-singleton verified %d, failed %d); singletons not excludable: %d; LP over verified support+singletons %.6f' % (
        val, len(cols), len(supp), len([c for c in good if c.bit_count() > 1]), bad, sing_bad, v2))
    json.dump({'hist': hist, 'final_lp': val, 'verified_lp': v2, 'support_failed': bad, 'singletons_not_excludable': sing_bad,
               'cols': [hex(c) for c in cols], 'time_s': time.time() - t0}, open('cg_full_ub.json', 'w'))
