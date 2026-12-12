#!/usr/bin/env python3
"""Uniform weighted-word bound over a convex piece R of the outer region:
R = {Tr G = 1, Tr(H_i G) >= 0 for polytope cuts H_i} n {extra half-spaces Tr(X_j G) >= 0}
   [n ball ||3(G - c)||_F <= r].
Symmetrised column generation (symmetries preserving the extra half-spaces),
best-first pricing, Farley bounds; stops when the bound exceeds --target.

Usage: run_piece.py TAG --cuts data/wcuts_c1.json --extra X.json [--ball r --center hvec]
       [--minutes M] [--budget B] [--init f1.json ...] [--target 6]
Numerical (Clarabel, HiGHS).
"""
import argparse
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from geom import Geometry, act_G  # noqa: E402
from oracle import RegionOracle3, CompositeOracle, hmat, hvec  # noqa: E402
import cg  # noqa: E402


def preserves(sym, Xs):
    keys = [tuple(np.round(hvec(X / np.linalg.norm(X)), 7)) for X in Xs]
    for X in Xs:
        Y = act_G(sym, X)
        k = tuple(np.round(hvec(Y / np.linalg.norm(Y)), 7))
        if k not in keys:
            return False
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('tag')
    ap.add_argument('--cuts', default=os.path.join(HERE, 'data', 'wcuts_c1.json'))
    ap.add_argument('--extra', default=None)
    ap.add_argument('--ball', type=float, default=None)
    ap.add_argument('--center', default=None)
    ap.add_argument('--minutes', type=float, default=30)
    ap.add_argument('--budget', type=int, default=20000)
    ap.add_argument('--target', type=float, default=6.0)
    ap.add_argument('--init', nargs='*', default=[])
    ap.add_argument('--wit', nargs='*', default=[], help='hvec csv witness states inside R')
    ap.add_argument('--multi', type=int, default=0, help='multi-column pricing: keep this many columns per round')
    ap.add_argument('--smooth', type=float, default=0.0, help='Wentges smoothing parameter alpha (0 = off)')
    a = ap.parse_args()
    geo = Geometry()
    cuts = [hmat(c['H']) for c in json.load(open(a.cuts))['cuts']]
    extra = [hmat(x) for x in json.load(open(a.extra))] if a.extra else []
    center = np.eye(3) / 3 if a.center is None else hmat([float(t) for t in a.center.split(',')])
    reg = RegionOracle3(geo, cuts + extra, ball=a.ball, center=center)
    syms_all = geo.symmetries()
    syms = [s for s in syms_all if preserves(s, extra) and
            (a.ball is None or np.allclose(act_G(s, center), center, atol=1e-10))]
    wits = []
    cand = [np.eye(3) / 3, hmat(json.load(open(os.path.join(HERE, 'data', 'wcenter.json')))['center']),
            np.diag([0.3, 0.3, 0.4]).astype(complex)] + [hmat([float(t) for t in w.split(',')]) for w in a.wit]
    for Gw in cand:
        inside = all(np.real(np.trace(H @ Gw)) / np.linalg.norm(H) >= -1e-9 for H in cuts + extra)
        if a.ball is not None:
            inside = inside and np.linalg.norm(3 * (Gw - center)) <= a.ball + 1e-12
        if inside:
            wits.append(Gw)
    ro = CompositeOracle(geo, reg, wits)
    t0 = time.time()
    init = []
    for f in a.init:
        d = json.load(open(f))
        for h in d['cols']:
            c = int(h, 16)
            E = geo.ALLG
            for w in cg.mask_bits(c):
                E &= geo.elig[w]
            if E and ro.feasible(E):
                init.append(geo.closure(E))
    log = open(os.path.join(HERE, 'logs', 'piece_%s.log' % a.tag), 'w')
    print(json.dumps({'tag': a.tag, 'cuts': len(cuts), 'extra': [[float(v) for v in hvec(X)] for X in extra],
                      'ball': a.ball, 'symmetries': len(syms), 'witnesses': len(wits), 'init_cols': len(init),
                      'init_time': round(time.time() - t0, 1)}), file=log, flush=True)
    if a.smooth:
        res, cols, mu, hist = cg.colgen_smooth(geo, ro, init, syms=syms, node_budget=a.budget, minutes=a.minutes,
                                               log=log, target=a.target, keep=max(a.multi, 10),
                                               ckpt=os.path.join(HERE, 'data', 'ckpt_%s.json' % a.tag),
                                               alpha=a.smooth)
    elif a.multi:
        res, cols, mu, hist = cg.colgen_multi(geo, ro, init, syms=syms, node_budget=a.budget, minutes=a.minutes,
                                              log=log, target=a.target, keep=a.multi,
                                              ckpt=os.path.join(HERE, 'data', 'ckpt_%s.json' % a.tag))
    else:
        res, cols, mu, hist = cg.colgen(geo, ro, init, syms=syms, node_budget=a.budget, minutes=a.minutes, log=log,
                                        verbose=False, target=a.target)
    res.update({'tag': a.tag, 'symmetries': len(syms), 'oracle_stats': ro.stats, 'time': round(time.time() - t0, 1)})
    # keep the dual achieving the best Farley bound: recompute from history is not possible; store final mu
    out = dict(res)
    out['mu'] = {str(i): float(v) for i, v in enumerate(mu) if v > 1e-12}
    out['cols'] = [hex(c) for c in cols]
    json.dump(out, open(os.path.join(HERE, 'data', 'piece_%s.json' % a.tag), 'w'))
    print(json.dumps(res), file=log, flush=True)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
