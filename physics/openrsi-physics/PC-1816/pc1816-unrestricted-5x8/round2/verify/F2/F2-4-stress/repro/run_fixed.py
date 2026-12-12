#!/usr/bin/env python3
"""Fractional cover over all Bob POVMs at a fixed state marginal G (trace 1),
symmetrised column generation with complete best-first pricing.

Usage: run_fixed.py TAG 'g11,g22,g33[,re12,im12,re13,im13,re23,im23]' [minutes] [node_budget] [init_cols.json ...]
Writes data/fixed_TAG.json (summary, dual mu, columns) and logs/fixed_TAG.log.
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
from oracle import FixedOracle, hmat  # noqa: E402
import cg  # noqa: E402


def parse_G(s):
    x = [float(t) for t in s.split(',')]
    if len(x) == 3:
        x = x + [0] * 6
    G = hmat(x)
    return G / np.trace(G).real


def initial_columns(geo, feas):
    sys.path.insert(0, os.path.join(geo_root(), 'search'))
    from evaluator import Config
    C = Config(geo.alice_float)
    ms = C.candidate_masks(include_free=False)
    cols = []
    # map evaluator word order to ours (identical: itertools.product over bases)
    for mk in ms:
        # eligible generators of the mask, then closure if feasible
        E = geo.ALLG
        x = mk
        while x:
            low = x & -x
            E &= geo.elig[low.bit_length() - 1]
            x ^= low
        if E and feas.feasible(E):
            cols.append(geo.closure(E))
    return cols


def geo_root():
    return '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


def main():
    tag = sys.argv[1]
    G = parse_G(sys.argv[2])
    minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 30
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
    extra = sys.argv[5:]
    geo = Geometry()
    syms_all = geo.symmetries()
    syms = [s for s in syms_all if np.allclose(act_G(s, G), G, atol=1e-10)]
    feas = FixedOracle(geo, G)
    t0 = time.time()
    init = initial_columns(geo, feas)
    for f in extra:
        d = json.load(open(f))
        for h in d['cols']:
            c = int(h, 16)
            E = geo.ALLG
            for w in cg.mask_bits(c):
                E &= geo.elig[w]
            if E and feas.feasible(E):
                init.append(geo.closure(E))
    os.makedirs(os.path.join(HERE, 'logs'), exist_ok=True)
    os.makedirs(os.path.join(HERE, 'data'), exist_ok=True)
    log = open(os.path.join(HERE, 'logs', 'fixed_%s.log' % tag), 'w')
    print(json.dumps({'tag': tag, 'G': [[str(z) for z in row] for row in G], 'symmetries': len(syms),
                      'init_cols': len(init), 'init_time': round(time.time() - t0, 1)}), file=log, flush=True)
    if os.environ.get('CG_MULTI'):
        res, cols, mu, hist = cg.colgen_multi(geo, feas, init, syms=syms, node_budget=budget, minutes=minutes,
                                              log=log, target=float(os.environ.get('CG_TARGET', '1e9')),
                                              keep=int(os.environ['CG_MULTI']))
    else:
        res, cols, mu, hist = cg.colgen(geo, feas, init, syms=syms, node_budget=budget, minutes=minutes, log=log,
                                        verbose=False)
    res.update({'tag': tag, 'G_hvec': [float(v) for v in np.concatenate([np.diag(G).real,
                [G[0, 1].real, G[0, 1].imag, G[0, 2].real, G[0, 2].imag, G[1, 2].real, G[1, 2].imag]])],
                'symmetries': len(syms), 'time': round(time.time() - t0, 1)})
    # integer cover from generated columns
    try:
        sys.path.insert(0, os.path.join(geo_root(), 'search'))
        from cover import milp_min_cover
        k, sol = milp_min_cover(cols, geo.nw, time_limit=120)
        res['int_upper'] = k
        res['int_sizes'] = None if sol is None else sorted((popcount(x) for x in sol), reverse=True)
    except Exception as e:  # pragma: no cover
        res['int_error'] = repr(e)
    out = dict(res)
    out['mu'] = {str(i): float(v) for i, v in enumerate(mu) if v > 1e-12}
    out['cols'] = [hex(c) for c in cols]
    json.dump(out, open(os.path.join(HERE, 'data', 'fixed_%s.json' % tag), 'w'))
    print(json.dumps(res), file=log, flush=True)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
