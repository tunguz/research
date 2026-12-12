#!/usr/bin/env python3
"""Positive control for the independent pipeline (indep.Rho + indep.price) on a
different configuration: Cabello's five bases at G = I/3 must give fractional
cover 9 (column generation from singletons, LP by HiGHS, complete pricing by
indep.price with radius 0, i.e. I/3 in C(E)).  Numerical.
Writes results/control_cabello.json."""
import itertools
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402


class GeoGen(indep.Geo):
    def __init__(self, bases):
        def same(u, v):
            return abs(abs(np.vdot(u, v)) - 1) < 1e-9
        self.rays = [np.conj(np.asarray(v, dtype=complex)) / np.linalg.norm(v) for B in bases for v in B]
        self.m = len(bases)
        self.nr = len(self.rays)
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        lines = []
        for i, j in itertools.combinations(range(self.nr), 2):
            if same(self.rays[i], self.rays[j]):
                continue
            v = np.conj(np.cross(self.rays[i], self.rays[j]))
            v = v / np.linalg.norm(v)
            if not any(same(v, u) for u in lines):
                lines.append(v)
        self.lines = lines
        self.nl = len(lines)
        self.line_inc = [[s for s in range(self.nr) if abs(np.vdot(self.rays[s], v)) < 1e-9] for v in lines]
        self.planes = []
        for a in self.rays:
            u, s, vh = np.linalg.svd(a.reshape(1, 3).conj())
            self.planes.append(vh.conj().T[:, 1:])
        self.ng = self.nl + self.nr
        self.elig = []
        for wd in self.words:
            slots = [3 * x + o for x, o in enumerate(wd)]
            e = 0
            for l, I in enumerate(self.line_inc):
                if any(s in I for s in slots):
                    e |= 1 << l
            for s in slots:
                e |= 1 << (self.nl + s)
            self.elig.append(e)
        self.Lcol = [indep.phi(np.outer(v, v.conj())) for v in self.lines]
        self.Pcol = []
        for B in self.planes:
            u1, u2 = B[:, 0], B[:, 1]
            self.Pcol.append(np.array([indep.phi(np.outer(u1, u1.conj())), indep.phi(np.outer(u2, u2.conj())),
                                       indep.phi(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())),
                                       indep.phi(1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj()))]).T)

    def gens(self, E):
        L = [l for l in range(self.nl) if (E >> l) & 1]
        P = [p for p in range(self.nr) if (E >> (self.nl + p)) & 1]
        return L, P


def lp(cols, nw):
    rows, cs = [], []
    for j, W in enumerate(cols):
        rows += W
        cs += [j] * len(W)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cs)), shape=(nw, len(cols)))
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    return float(res.fun), np.maximum(-res.ineqlin.marginals, 0)


if __name__ == '__main__':
    t0 = time.time()
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]

    def flip(v, k):
        v = v.copy()
        v[k] = -v[k]
        return v
    alice = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    geo = GeoGen(alice)
    orc = indep.Rho(geo, None)
    cols = [[i] for i in range(geo.nw)]
    hist = []
    for it in range(200):
        val, mu = lp(cols, geo.nw)
        best, bestE, T, nodes = indep.price(geo, mu, orc, 0.0)
        hist.append({'iter': it, 'lp': val, 'price': best, 'farley': float(mu.sum() / max(1, best))})
        if best <= 1 + 1e-7:
            break
        cols.append(geo.closure(bestE))
    out = {'config': 'Cabello 5 bases', 'words': geo.nw, 'lines': geo.nl, 'final': hist[-1], 'iters': len(hist),
           'solver_failures': len(orc.fail), 'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'results', 'control_cabello.json'), 'w'), indent=1)
    print(json.dumps(out))
