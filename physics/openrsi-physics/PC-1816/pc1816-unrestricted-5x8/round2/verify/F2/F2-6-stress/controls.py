#!/usr/bin/env python3
"""Positive controls for the tooling behind the F2 negative searches (numerical).
(1) Seven-basis Fourier configuration at G = I/3 with the F2 column generation
    (cg.colgen, FixedOracle, 72 symmetries, projective initial columns as run_fixed.py): expect 7.
(2) Same F2 machinery driven as a REGION oracle on a tiny ball (r = 1e-4) around I/3:
    the union-family bound there must also come out at 7 (lower semicontinuity).
(3) Cabello's 5x9 Alice configuration at G = I with search/povm_check.column_generation
    (independent code path): expect 9.
Writes only to this folder."""
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
F2 = ROOT + '/round2/fourier/uniform'
OUT = os.path.dirname(os.path.abspath(__file__))


def fourier_fixed():
    sys.path.insert(0, F2)
    from geom import Geometry
    from oracle import FixedOracle, RegionOracle3, CompositeOracle
    import cg
    geo = Geometry()
    syms = geo.symmetries()
    t0 = time.time()
    feas = FixedOracle(geo, np.eye(3) / 3)
    sys.path.insert(0, ROOT + '/search')
    from evaluator import Config
    C = Config(geo.alice_float)
    init = []
    for mk in C.candidate_masks(include_free=False):   # projective special-line masks (as run_fixed.py)
        E = geo.ALLG
        x = mk
        while x:
            low = x & -x
            E &= geo.elig[low.bit_length() - 1]
            x ^= low
        if E and feas.feasible(E):
            init.append(geo.closure(E))
    res, cols, mu, hist = cg.colgen(geo, feas, init, syms=syms, node_budget=20000, minutes=8, verbose=False)
    out = {'control': 'fourier7_fixed_I3', 'result': res, 'iters': len(hist), 'time': round(time.time() - t0, 1)}
    print(json.dumps(out), flush=True)
    t0 = time.time()
    reg = RegionOracle3(geo, [], ball=1e-4, center=np.eye(3) / 3)
    ro = CompositeOracle(geo, reg, [np.eye(3) / 3])
    res2, cols2, mu2, hist2 = cg.colgen(geo, ro, cols, syms=syms, node_budget=20000, minutes=6, verbose=False,
                                        target=6.999)
    out2 = {'control': 'fourier7_region_ball_1e-4', 'result': res2, 'iters': len(hist2),
            'time': round(time.time() - t0, 1)}
    print(json.dumps(out2), flush=True)
    return [out, out2]


def cabello():
    sys.path.insert(0, ROOT + '/search')
    import povm_check as P
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]

    def flip(v, k):
        v = v.copy()
        v[k] = -v[k]
        return v
    alice = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    t0 = time.time()
    tstar, complete = P.column_generation(alice, G=None, verbose=False)
    out = {'control': 'cabello5x9_fixed_I', 'fractional_cover': float(tstar), 'complete': bool(complete),
           'time': round(time.time() - t0, 1)}
    print(json.dumps(out), flush=True)
    return [out]


if __name__ == '__main__':
    which = sys.argv[1]
    res = None
    if which == 'both':
        res = fourier_fixed() + cabello()
    elif which == 'fourier':
        res = fourier_fixed()
    else:
        res = cabello()
    json.dump(res, open(os.path.join(OUT, 'controls_%s.json' % which), 'w'), indent=1, default=str)
