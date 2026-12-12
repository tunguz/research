#!/usr/bin/env python3
"""Fractional POVM cover at fixed non-maximal states across W for one Alice
configuration.  Sample states: the 16 extreme points returned by the W
support-function SDPs and their centroid.  Column generation at a fixed G is
a valid lower bound at that G (extra initial columns only lower the LP)."""
import json
import os
import sys
import time
import warnings
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def extreme_points(alice):
    import cvxpy as cp
    import w_extent as WE
    from evaluator import Config
    C = Config(alice)
    G, cons = WE.build_W(C)
    pts = []
    for D in WE.gellmann():
        for sgn in (1, -1):
            p = cp.Problem(cp.Maximize(sgn * cp.real(cp.trace(D @ G))), cons)
            p.solve(solver=cp.CLARABEL)
            pts.append(G.value.copy())
    return pts


def job(arg):
    warnings.filterwarnings('ignore')
    import library_sweep as LS
    import povm_check as PC
    lib, idx, Gre, Gim = arg
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    G = np.array(Gre) + 1j * np.array(Gim)
    G = (G + G.conj().T) / 2
    t = time.time()
    tau, done = PC.column_generation(alice, G=3 * G / np.trace(G).real, verbose=False, node_limit=300_000)
    return float(np.real(np.trace(G @ G)) / np.real(np.trace(G)) ** 2), tau, done, time.time() - t


def main():
    warnings.filterwarnings('ignore')
    import library_sweep as LS
    lib = sys.argv[1]
    idx = tuple(int(t) for t in sys.argv[2].split(','))
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    pts = extreme_points(alice)
    pts.append(sum(pts) / len(pts))
    args = [(lib, idx, P.real.tolist(), P.imag.tolist()) for P in pts]
    with Pool(len(args)) as P:
        res = P.map(job, args)
    for (pur, tau, done, dt) in sorted(res, key=lambda r: r[1]):
        print('purity %.4f  fractional POVM cover %.3f  (pricing complete: %s, %.0fs)' % (pur, tau, done, dt))
    json.dump({'lib': lib, 'idx': idx, 'results': res}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
              'results', 'state_probe_%s_%s.json' % (lib, '-'.join(map(str, idx)))), 'w'), indent=1)


if __name__ == '__main__':
    main()
