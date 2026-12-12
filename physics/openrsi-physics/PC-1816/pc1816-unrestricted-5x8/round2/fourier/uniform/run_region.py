#!/usr/bin/env python3
"""Uniform weighted-word bound over a region R of state marginals:
fractional cover of the union family {T : C(T) meets R} by symmetrised column
generation with best-first pricing (Farley bounds valid at every iteration).

R = {Tr G = 1, Tr(H_i G) >= 0 (polytope cuts)} [ intersected with the ball
||3(G - c)||_F <= r ].  Only cuts whose hyperplane meets the ball are kept.

Usage: run_region.py TAG CUTS.json RADIUS|none CENTER(hvec csv|I) MINUTES BUDGET [INIT.json ...]
Numerical (Clarabel, HiGHS).
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from geom import Geometry, act_G, popcount  # noqa: E402
from oracle import RegionOracle3, CompositeOracle, hmat, hvec, TW  # noqa: E402
import cg  # noqa: E402


def load_cuts(path):
    d = json.load(open(path))
    return [(c['word'], hmat(c['H'])) for c in d['cuts']]


def relevant_cuts(cuts, center, r):
    out = []
    for w, H in cuts:
        H0 = H - np.trace(H).real / 3 * np.eye(3)
        nrm = np.linalg.norm(H0)
        val = float(np.real(np.trace(H @ center)))
        if r is None or nrm < 1e-12 or 3 * val / nrm <= r + 1e-9:
            out.append((w, H))
    return out


def main():
    tag, cutsf, rad, cen = sys.argv[1:5]
    minutes = float(sys.argv[5])
    budget = int(sys.argv[6])
    inits = sys.argv[7:]
    geo = Geometry()
    r = None if rad == 'none' else float(rad)
    center = np.eye(3) / 3 if cen == 'I' else hmat([float(t) for t in cen.split(',')])
    center = center / np.trace(center).real
    cuts = relevant_cuts(load_cuts(cutsf), center, r)
    Hs = [H for _, H in cuts]
    reg = RegionOracle3(geo, Hs, ball=r, center=center)
    wits = []
    cand = [np.eye(3) / 3, hmat(json.load(open(os.path.join(HERE, 'data', 'wcenter.json')))['center']),
            np.diag([0.3, 0.3, 0.4]).astype(complex)]
    for Gw in cand:
        inside = all(np.real(np.trace(H @ Gw)) / np.linalg.norm(H) >= -1e-9 for H in Hs)
        if r is not None:
            inside = inside and np.linalg.norm(3 * (Gw - center)) <= r + 1e-12
        if inside:
            wits.append(Gw)
    ro = CompositeOracle(geo, reg, wits)
    syms_all = geo.symmetries()
    # symmetries preserving the region: the cut set is symmetric; need the centre fixed
    syms = [s for s in syms_all if np.allclose(act_G(s, center), center, atol=1e-10)]
    t0 = time.time()
    init = []
    for f in inits:
        d = json.load(open(f))
        for h in d['cols']:
            c = int(h, 16)
            E = geo.ALLG
            for w in cg.mask_bits(c):
                E &= geo.elig[w]
            if E and ro.feasible(E):
                init.append(geo.closure(E))
    os.makedirs(os.path.join(HERE, 'logs'), exist_ok=True)
    log = open(os.path.join(HERE, 'logs', 'region_%s.log' % tag), 'w')
    print(json.dumps({'tag': tag, 'radius': r, 'center': [float(v) for v in hvec(center)], 'cuts_used': len(Hs),
                      'symmetries': len(syms), 'init_cols': len(init), 'init_time': round(time.time() - t0, 1)}),
          file=log, flush=True)
    res, cols, mu, hist = cg.colgen(geo, ro, init, syms=syms, node_budget=budget, minutes=minutes, log=log,
                                    verbose=False, target=None)
    res.update({'tag': tag, 'radius': r, 'cuts_used': len(Hs), 'symmetries': len(syms), 'oracle_stats': ro.stats,
                'time': round(time.time() - t0, 1)})
    out = dict(res)
    out['mu'] = {str(i): float(v) for i, v in enumerate(mu) if v > 1e-12}
    out['cols'] = [hex(c) for c in cols]
    out['G_witness'] = {}
    json.dump(out, open(os.path.join(HERE, 'data', 'region_%s.json' % tag), 'w'))
    print(json.dumps(res), file=log, flush=True)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
