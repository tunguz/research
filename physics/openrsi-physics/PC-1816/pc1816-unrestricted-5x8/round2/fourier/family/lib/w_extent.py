#!/usr/bin/env python3
"""Extent of W = {G >= 0, Tr G = 1 : every Alice word is excludable with
Bob outcomes decomposing G}.  A perfect game (any number of Bob settings)
forces G in W.  We compute the support function of W in the 8 traceless
Hermitian directions (both signs) and the maximal value of Tr(G^2) along
them; if W = {I/3}, only the maximally entangled state can be used."""
import itertools
import os
import sys
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evaluator import Config

warnings.filterwarnings('ignore')


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def build_W(C):
    import cvxpy as cp
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    planes = {}
    for s, a in enumerate(C.rays):
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        planes[C.slot[s]] = np.array([vh[1].conj(), vh[2].conj()]).T
    for w in C.words:
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(C.m)]
        acc = 0
        for x, Y in enumerate(Ys):
            U = planes[(x, w[x])]
            acc = acc + U @ Y @ U.conj().T
        cons += [acc == G] + [Y >> 0 for Y in Ys]
    return G, cons


def extent(alice):
    import cvxpy as cp
    C = Config(alice)
    G, cons = build_W(C)
    out = []
    pts = []
    for D in gellmann():
        for sgn in (1, -1):
            prob = cp.Problem(cp.Maximize(sgn * cp.real(cp.trace(D @ G))), cons)
            prob.solve(solver=cp.CLARABEL)
            if prob.status not in ('optimal', 'optimal_inaccurate'):
                return None
            out.append(sgn * prob.value)
            pts.append(G.value.copy())
    purities = [float(np.real(np.trace(P @ P))) for P in pts]
    return np.array(out), max(purities)


if __name__ == '__main__':
    import library_sweep as LS
    lib = sys.argv[1]
    LS.init(lib)
    for spec in sys.argv[2:]:
        idx = [int(t) for t in spec.split(',')]
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
        r = extent(alice)
        if r is None:
            print(spec, 'W empty (no state lets every word be excluded)')
        else:
            sup, pur = r
            print(spec, 'max |support| %.4f' % np.max(np.abs(sup)), 'max purity among extreme points %.4f (1/3 = %.4f)' % (pur, 1 / 3))
