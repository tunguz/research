#!/usr/bin/env python3
"""Numerical cross-check (floating point, Clarabel) of the lemma of claim F2-2
directly on W, built independently from the definition:
  W = {G : Tr G = 1, for every word w: G = sum_{a in w} P_{w,a}, P_{w,a} PSD on a^perp}
for the seven-basis Fourier configuration (rays built from the definition here;
the set of bases is closed under conjugation, so steered/unsteered is immaterial).
Objectives:
  min G33                                   (lemma predicts 1/3)
  min G33 - G11 - Re(e^{-i t} G12), several t  (lemma predicts >= 0, = 0 at I/3)
  min G33 - G22 - Re(e^{-i t} G12), several t
  max G33                                   (track reports about 0.4; sanity only)
Also re-evaluates all 552 cuts at each optimal G (min over the 552 of Tr(H G)).
"""
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np
import scipy.sparse as sp
import cvxpy as cp
from itertools import product

w = np.exp(2j * np.pi / 3)
zeta = np.exp(1j * np.pi / 3)


def rays_def():
    B = [[np.eye(3)[:, k] for k in range(3)]]
    for b in range(6):
        B.append([np.array([1, w ** k, zeta ** b * w ** (2 * k)]) / np.sqrt(3) for k in range(3)])
    return B


def plane(a):
    # orthonormal basis of a^perp
    Q, _ = np.linalg.qr(np.column_stack([a, np.eye(3)]))
    # Q[:,0] parallel to a; columns 1,2 span a^perp
    U = Q[:, 1:3]
    assert np.allclose(a.conj() @ U, 0, atol=1e-12)
    return U


def hcoords(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def main():
    out = sys.argv[1]
    bases = rays_def()
    rays = [a for B in bases for a in B]
    maps = []
    for a in rays:
        U = plane(a)
        e = np.eye(2)
        Ep = U @ np.outer(e[0], e[0]) @ U.conj().T
        Eq = U @ np.outer(e[1], e[1]) @ U.conj().T
        Er = U @ (np.outer(e[0], e[1]) + np.outer(e[1], e[0])) @ U.conj().T
        Ei = U @ (1j * np.outer(e[0], e[1]) - 1j * np.outer(e[1], e[0])) @ U.conj().T
        maps.append(np.column_stack([hcoords(Ep), hcoords(Eq), hcoords(Er), hcoords(Ei)]))  # 9 x 4
    words = list(product(range(3), repeat=7))
    nw = len(words)
    nb = nw * 7
    rows, cols, vals = [], [], []
    for iw, wd in enumerate(words):
        for x, o in enumerate(wd):
            s = 3 * x + o
            blk = iw * 7 + x
            M = maps[s]
            for r in range(9):
                for c in range(4):
                    if abs(M[r, c]) > 1e-15:
                        rows.append(iw * 9 + r)
                        cols.append(blk * 4 + c)
                        vals.append(M[r, c])
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nw * 9, nb * 4))
    Bm = sp.kron(sp.csr_matrix(np.ones((nw, 1))), sp.eye(9)).tocsr()
    X = cp.Variable(nb * 4)
    g = cp.Variable(9)
    p = X[0::4]
    q = X[1::4]
    rr = X[2::4]
    ri = X[3::4]
    cons = [A @ X == Bm @ g, g[0] + g[1] + g[2] == 1,
            cp.SOC(p + q, cp.vstack([2 * rr, 2 * ri, p - q]), axis=0)]
    cuts = json.load(open(sys.argv[2]))['cuts']
    table = json.load(open(sys.argv[3]))['ray_table']
    # cuts as floats: entries (a,b) = a + b w
    Hs = [np.array([[c['H'][i][j][0] + c['H'][i][j][1] * w for j in range(3)] for i in range(3)]) for c in cuts]
    Hs = [H / np.abs(H).max() for H in Hs]

    def G_of(gv):
        G = np.diag(gv[:3]).astype(complex)
        G[0, 1] = gv[3] + 1j * gv[4]
        G[0, 2] = gv[5] + 1j * gv[6]
        G[1, 2] = gv[7] + 1j * gv[8]
        G[1, 0] = np.conj(G[0, 1])
        G[2, 0] = np.conj(G[0, 2])
        G[2, 1] = np.conj(G[1, 2])
        return G

    tests = [('min G33', g[2], 'min')]
    for t in [0, np.pi / 6, np.pi / 4, np.pi / 3, np.pi / 2, 2 * np.pi / 3, np.pi, 4 * np.pi / 3, 5 * np.pi / 3, 1.0, 2.5]:
        c, s = np.cos(t), np.sin(t)
        # Re(e^{-it} G12) = c Re G12 + s Im G12
        tests.append(('min G33-G11-Re(e^-it G12), t=%.4f' % t, g[2] - g[0] - (c * g[3] + s * g[4]), 'min'))
        tests.append(('min G33-G22-Re(e^-it G12), t=%.4f' % t, g[2] - g[1] - (c * g[3] + s * g[4]), 'min'))
    tests.append(('max G33', g[2], 'max'))
    results = []
    for name, obj, sense in tests:
        t0 = time.time()
        prob = cp.Problem(cp.Minimize(obj) if sense == 'min' else cp.Maximize(obj), cons)
        try:
            val = prob.solve(solver='CLARABEL')
        except Exception as e:  # noqa
            results.append({'test': name, 'error': str(e)})
            continue
        gv = g.value
        G = G_of(gv)
        ev = np.linalg.eigvalsh(G)
        cutvals = [float(np.real(np.trace(H @ G))) for H in Hs]
        r = {'test': name, 'status': prob.status, 'value': float(val), 'G_coords': [float(x) for x in gv],
             'eig': [float(x) for x in ev], 'G33': float(gv[2]), 'absG12': float(abs(G[0, 1])),
             'G33-G11-|G12|': float(gv[2] - gv[0] - abs(G[0, 1])), 'G33-G22-|G12|': float(gv[2] - gv[1] - abs(G[0, 1])),
             'min_cut_value_over_552': float(min(cutvals)), 'time': round(time.time() - t0, 1)}
        results.append(r)
        print(json.dumps(r), flush=True)
        json.dump(results, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
