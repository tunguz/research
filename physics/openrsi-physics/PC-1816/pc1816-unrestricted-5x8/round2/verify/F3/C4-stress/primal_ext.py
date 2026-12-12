#!/usr/bin/env python3
"""Primal eigenvalue extremes of W with explicit, numpy-verified decompositions.

For each orbit: PRIMAL model (G variable, G = sum_x U Y_{w,x} U^dag for every word,
Y >= 0 as 4-dim SOC, Tr G = 1).  Ascent v <- top (bottom) eigenvector of the
maximiser of v^dag G v (minimiser), started from the computed Gell-Mann extreme
point with the largest (smallest) eigenvalue.  The final G is returned together
with its decompositions; we re-verify every word in numpy (max residual of
sum_x U Y U^dag - G, min eigenvalue of all 2x2 blocks).  Then the point
G_s = I/3 + s (G - I/3) with s = 0.98 is checked again by the separate
feasibility routine of indep_w.Fam.member (so the reported eigenvalue is
attained strictly inside the computed boundary).
Label: numerical.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time

import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW  # noqa: E402

DATA = os.path.join(HERE, 'data')
I3 = np.eye(3, dtype=complex) / 3


def build_primal(F):
    import cvxpy as cp
    words = F.words
    nw, m = len(words), F.m
    rows, cols, vals = [], [], []
    for k, w in enumerate(words):
        for x in range(m):
            Rm = F.R[(x, w[x])]
            c0 = (k * m + x) * 4
            for i in range(9):
                for j in range(4):
                    if abs(Rm[i, j]) > 1e-15:
                        rows.append(k * 9 + i); cols.append(c0 + j); vals.append(Rm[i, j])
    A = sp.csr_matrix((vals, (rows, cols)), shape=(9 * nw, 4 * m * nw))
    Rep = sp.kron(np.ones((nw, 1)), sp.identity(9)).tocsr()
    y = cp.Variable(4 * m * nw)
    g = cp.Variable(9)
    Yr = cp.reshape(y, (4, m * nw), order='F')
    cpar = cp.Parameter(9)
    cons = [A @ y == Rep @ g, g[0] + g[1] + g[2] == 1,
            cp.SOC(Yr[0, :] + Yr[1, :], cp.vstack([2 * Yr[2, :], 2 * Yr[3, :], Yr[0, :] - Yr[1, :]]), axis=0)]
    prob = cp.Problem(cp.Maximize(cpar @ g), cons)
    return prob, cpar, g, y


def verify(F, G, yv):
    m = F.m
    yv = np.asarray(yv).reshape(m * len(F.words), 4)
    maxres, mineig = 0.0, np.inf
    for k, w in enumerate(F.words):
        acc = np.zeros((3, 3), complex)
        for x in range(m):
            p, q, r, s = yv[k * m + x]
            Y = np.array([[p, r + 1j * s], [r - 1j * s, q]])
            mineig = min(mineig, np.linalg.eigvalsh(Y)[0])
            U = F.U[(x, w[x])]
            acc += U @ Y @ U.conj().T
        maxres = max(maxres, np.abs(acc - G).max())
    return float(maxres), float(mineig)


def run(nm, iters=10):
    import cvxpy as cp
    t0 = time.time()
    F = IW.Fam(nm)
    prob, cpar, g, y = build_primal(F)
    sup = json.load(open(os.path.join(DATA, 'sup_' + nm.replace(':', '_').replace('|', '-') + '.json')))
    pts = [np.array([[complex(*z) for z in row] for row in p['G']]) for p in sup['points'].values() if p]
    pts = [P / np.trace(P).real for P in pts]
    rec = {'name': nm, 'm': F.m}
    for which, sgn in (('max', 1.0), ('min', -1.0)):
        G0 = max(pts, key=lambda P: sgn * (np.linalg.eigvalsh(P)[-1] if which == 'max' else np.linalg.eigvalsh(P)[0]))
        ev, V = np.linalg.eigh(G0)
        v = V[:, -1] if which == 'max' else V[:, 0]
        hist = []
        best = None
        for _ in range(iters):
            cpar.value = sgn * IW.inner(np.outer(v, v.conj()))
            prob.solve(solver=cp.CLARABEL)
            if prob.status not in ('optimal', 'optimal_inaccurate'):
                hist.append(prob.status); break
            G = IW.h2H(np.asarray(g.value))
            G = (G + G.conj().T) / 2
            ev, V = np.linalg.eigh(G)
            lam = float(ev[-1] if which == 'max' else ev[0])
            hist.append(lam)
            if best is None or sgn * lam > sgn * best[0]:
                best = (lam, G.copy(), np.asarray(y.value).copy(), prob.status)
            if len(hist) > 1 and isinstance(hist[-2], float) and abs(hist[-1] - hist[-2]) < 1e-8:
                break
            v = V[:, -1] if which == 'max' else V[:, 0]
        lam, G, yv, st = best
        res, mineig = verify(F, G, yv)
        Gs = I3 + 0.98 * (G - I3)
        mem = F.member(Gs)
        rec[which] = {'lam': lam, 'status': st, 'hist': hist, 'eig': [float(e) for e in np.linalg.eigvalsh(G)],
                      'purity': float(np.trace(G @ G).real), 'max_residual': res, 'min_block_eig': mineig,
                      'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
                      's098': {'eig': [float(e) for e in np.linalg.eigvalsh(Gs)], **mem}}
    rec['time'] = round(time.time() - t0, 1)
    json.dump(rec, open(os.path.join(DATA, 'pext_' + nm.replace(':', '_').replace('|', '-') + '.json'), 'w'), indent=1)
    print(nm, 'lam_max %.5f (res %.1e, blk %.1e; s=0.98: %s eig %.5f res %.1e blk %.1e)' % (
        rec['max']['lam'], rec['max']['max_residual'], rec['max']['min_block_eig'], rec['max']['s098']['status'],
        rec['max']['s098']['eig'][-1], rec['max']['s098'].get('max_residual', np.nan), rec['max']['s098'].get('min_block_eig', np.nan)),
          '| lam_min %.5f (res %.1e, blk %.1e; s=0.98: %s eig %.5f res %.1e blk %.1e)' % (
        rec['min']['lam'], rec['min']['max_residual'], rec['min']['min_block_eig'], rec['min']['s098']['status'],
        rec['min']['s098']['eig'][0], rec['min']['s098'].get('max_residual', np.nan), rec['min']['s098'].get('min_block_eig', np.nan)),
          '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    names = sys.argv[1:]
    if len(names) == 1 and os.path.exists(names[0]):
        names = [l.strip() for l in open(names[0]) if l.strip()]
    for nm in names:
        run(nm)
