#!/usr/bin/env python3
"""Numerical (SDP, Clarabel via cvxpy) cross-check of W for the seven-basis
Fourier configuration, built from the definition with my own code:
  W = {G PSD, Tr G = 1 : for every word w, G = sum_{a in w} X_{w,a}, X_{w,a} in PSD(a^perp)}.
Each X_{w,a} = N_a Y N_a^+ with N_a an orthonormal basis (3x2) of a^perp and Y a
2x2 Hermitian PSD matrix (second-order cone). All 2187 words are included.
Objectives: min G33; min Tr(H G)/||H|| for one representative cut per orbit
(and the six structured cuts); min G33 - G11 - Re(e^{-i th} G12) and
G33 - G22 - Re(e^{-i th} G12) for several th; and the G13 extent on the slab
G33 <= 1/3 + delta.
Usage: python sdp_W.py CUTS.json RAYTABLE.json OUT.json
"""
import itertools
import json
import sys
import time

import cvxpy as cp
import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import verify_cuts_indep as V  # noqa: E402


def cplx(x):
    return float(x[0]) + 1j * float(x[1]) * np.sqrt(3.0)


def main():
    cuts = json.load(open(sys.argv[1]))['cuts']
    table = json.load(open(sys.argv[2]))['ray_table']
    tab = [[np.array([cplx(V.from_aw(z)) for z in a]) for a in B] for B in table]
    rays = [a / np.linalg.norm(a) for B in tab for a in B]
    Ns = []
    for a in rays:
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        Ns.append(vh[1:].conj().T)
    # real parametrisation of 3x3 Hermitian G: 9 reals
    g = cp.Variable(9)          # G11, G22, G33, Re12, Im12, Re13, Im13, Re23, Im23

    def Gentry_expr():
        return g
    cons = [g[0] + g[1] + g[2] == 1]
    # PSD of G (3x3 Hermitian) via real 6x6 embedding
    Gr = cp.bmat([[g[0], g[3], g[5]], [g[3], g[1], g[7]], [g[5], g[7], g[2]]])
    Gi = cp.bmat([[0, g[4], g[6]], [-g[4], 0, g[8]], [-g[6], -g[8], 0]])
    cons.append(cp.bmat([[Gr, -Gi], [Gi, Gr]]) >> 0)
    t0 = time.time()
    # per ray: linear map from Y (y1, y2, y3, y4) -> 9 real coords of N Y N^+
    maps = []
    for N in Ns:
        Ms = []
        basisY = [np.array([[1, 0], [0, 0]], complex), np.array([[0, 0], [0, 1]], complex),
                  np.array([[0, 1], [1, 0]], complex), np.array([[0, 1j], [-1j, 0]], complex)]
        for B in basisY:
            X = N @ B @ N.conj().T
            Ms.append([X[0, 0].real, X[1, 1].real, X[2, 2].real, X[0, 1].real, X[0, 1].imag,
                       X[0, 2].real, X[0, 2].imag, X[1, 2].real, X[1, 2].imag])
        maps.append(np.array(Ms).T)       # 9 x 4
    words = list(itertools.product(range(3), repeat=7))
    nY = len(words) * 7
    Y = cp.Variable((nY, 4))
    # SOC: y1 + y2 >= ||(y1 - y2, 2 y3, 2 y4)||  (Y = [[y1, y3 + i y4], [y3 - i y4, y2]] PSD)
    cons.append(cp.SOC(Y[:, 0] + Y[:, 1], cp.hstack([cp.reshape(Y[:, 0] - Y[:, 1], (nY, 1)),
                                                      2 * Y[:, 2:3], 2 * Y[:, 3:4]]), axis=1))
    # equality: for each word sum_a maps[a] @ Y[row] = g  -> build sparse matrix
    import scipy.sparse as sp
    rows, cols, vals = [], [], []
    for wi, w in enumerate(words):
        for x, o in enumerate(w):
            r = 3 * x + o
            yrow = wi * 7 + x
            M = maps[r]
            for i in range(9):
                for k in range(4):
                    if abs(M[i, k]) > 1e-15:
                        rows.append(wi * 9 + i)
                        cols.append(yrow * 4 + k)
                        vals.append(M[i, k])
    A = sp.csr_matrix((vals, (rows, cols)), shape=(len(words) * 9, nY * 4))
    Yflat = cp.reshape(Y, (nY * 4,), order='C')
    Gstack = cp.hstack([g] * len(words))
    cons.append(A @ Yflat == Gstack)
    print('model built %.1fs' % (time.time() - t0), flush=True)

    def hvec_of_cut(c):
        H = [[V.from_aw(c['H'][i][j]) for j in range(3)] for i in range(3)]
        Hc = np.array([[cplx(H[i][j]) for j in range(3)] for i in range(3)])
        # Tr(H G) = sum H_ii G_ii + 2 Re(H_ij conj(G_ij))... careful: Tr(HG) = sum_ij H_ij G_ji = sum_ij H_ij conj(G_ij)
        v = np.zeros(9)
        v[0], v[1], v[2] = Hc[0, 0].real, Hc[1, 1].real, Hc[2, 2].real
        for (i, j), (kr, ki) in zip(((0, 1), (0, 2), (1, 2)), ((3, 4), (5, 6), (7, 8))):
            # H_ij conj(G_ij) + H_ji conj(G_ji) = 2 Re(H_ij conj(G_ij)) = 2 (ReH ReG + ImH ImG)
            v[kr] = 2 * Hc[i, j].real
            v[ki] = 2 * Hc[i, j].imag
        return v, np.linalg.norm(Hc, 'fro')

    results = {}

    def solve(name, obj, extra=()):
        t = time.time()
        prob = cp.Problem(cp.Minimize(obj), cons + list(extra))
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception as e:  # noqa: BLE001
            results[name] = {'status': 'error ' + str(e)[:200]}
            print(name, results[name], flush=True)
            return
        results[name] = {'status': prob.status, 'value': float(prob.value) if prob.value is not None else None,
                         'G': [float(x) for x in g.value] if g.value is not None else None,
                         'time': round(time.time() - t, 1)}
        print(name, json.dumps(results[name]), flush=True)
        json.dump(results, open(sys.argv[3], 'w'), indent=1)

    solve('min_G33', g[2])
    # one representative per orbit: pick the first cut of each distinct (abs-entry-scale) class + six structured
    reps = list(range(546, 552))
    # all non-structured cuts are big-integer; sample 8 spread indices for a min Tr(HG) check
    reps += [0, 72, 150, 230, 300, 380, 460, 530]
    for i in reps:
        v, nrm = hvec_of_cut(cuts[i])
        solve('min_cut_%d_over_normF' % i, (v @ g) / nrm)
    for th in (0.0, np.pi / 6, np.pi / 3, np.pi / 2, 2.0):
        c, s = np.cos(th), np.sin(th)
        # Re(e^{-i th} G12) = c Re12 + s Im12
        solve('min_G33-G11-Re(e^-ith G12)_th=%.4f' % th, g[2] - g[0] - (c * g[3] + s * g[4]))
        solve('min_G33-G22-Re(e^-ith G12)_th=%.4f' % th, g[2] - g[1] - (c * g[3] + s * g[4]))
    for delta in (1e-3, 1e-2):
        solve('max_ReG13_given_G33<=1/3+%g' % delta, -g[5], extra=[g[2] <= 1.0 / 3 + delta])
    results['note'] = 'numerical (Clarabel); words: all 2187'
    json.dump(results, open(sys.argv[3], 'w'), indent=1)


if __name__ == '__main__':
    main()
