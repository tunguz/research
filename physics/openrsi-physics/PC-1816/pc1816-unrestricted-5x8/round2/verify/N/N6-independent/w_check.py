#!/usr/bin/env python3
"""Independent NUMERICAL re-check of 'W = {I/3}' for the 10 E57 seven-basis
orbits (claim N6).  Own formulation (written from scratch):
  W = {G >= 0, tr G = 1 : for every word w, G = sum_x U_x Y_{w,x} U_x^dag with
       Y_{w,x} >= 0 (2x2), U_x an orthonormal 3x2 basis of a_{x,w_x}^perp }.
Each 2x2 block Y = s0 I + s1 sx + s2 sy + s3 sz is PSD iff s0 >= |(s1,s2,s3)|
(second-order cone).  We maximise tr(B G) for the 16 directions +-B_k (B_k the
8 Gell-Mann matrices) and report max |tr(B (G - I/3))|; also max lambda_min(G).
Solver selectable (SCS or CLARABEL) via cvxpy.  Usage:
  w_check.py SOLVER out.jsonl idx1 [idx2 ...]   (idx as comma lists)
"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import scipy.sparse as sp  # noqa: E402
import cvxpy as cp  # noqa: E402


def library():
    vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        if np.linalg.norm(v) < 1e-9:
            continue
        v = v / np.linalg.norm(v)
        if not any(abs(abs(np.vdot(r, v)) - 1) < 1e-9 for r in rays):
            rays.append(v)
    n = len(rays)
    Gm = np.abs(np.array(rays).conj() @ np.array(rays).T) < 1e-9
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) if Gm[i, j]
             for k in range(j + 1, n) if Gm[i, k] and Gm[j, k]]
    return rays, bases


PAULI = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]
PAIRS = [(0, 1), (0, 2), (1, 2)]


def hvec(M):
    out = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    for i, j in PAIRS:
        out += [M[i, j].real, M[i, j].imag]
    return np.array(out)


def gellmann():
    B = []
    for i, j in PAIRS:
        M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; B.append(M)
        M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; B.append(M)
    B.append(np.diag([1, -1, 0]).astype(complex))
    B.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return B


def perp_basis(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def build(idx, rays, bases):
    al = [[rays[t] for t in bases[b]] for b in idx]
    m = len(idx)
    M = {}
    for x in range(m):
        for o in range(3):
            U = perp_basis(al[x][o])
            assert np.allclose(al[x][o].conj() @ U, 0)
            M[(x, o)] = np.array([hvec(U @ P @ U.conj().T) for P in PAULI]).T   # 9 x 4
    words = list(itertools.product(range(3), repeat=m))
    nw = len(words)
    nblk = nw * m
    rows, cols, vals = [], [], []
    for wi, w in enumerate(words):
        for x in range(m):
            Mx = M[(x, w[x])]
            blk = wi * m + x
            for r in range(9):
                for c in range(4):
                    if abs(Mx[r, c]) > 1e-14:
                        rows.append(wi * 9 + r); cols.append(blk * 4 + c); vals.append(Mx[r, c])
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nw * 9, nblk * 4))
    return A, nw, nblk


def run(idx, solver, rays, bases):
    A, nw, nblk = build(idx, rays, bases)
    y = cp.Variable(nblk * 4)
    Y = cp.reshape(y, (nblk, 4), order='C')
    Gv = cp.Variable((3, 3), hermitian=True)
    g = cp.hstack([cp.real(Gv[0, 0]), cp.real(Gv[1, 1]), cp.real(Gv[2, 2]),
                   cp.real(Gv[0, 1]), cp.imag(Gv[0, 1]), cp.real(Gv[0, 2]), cp.imag(Gv[0, 2]),
                   cp.real(Gv[1, 2]), cp.imag(Gv[1, 2])])
    E = sp.kron(np.ones((nw, 1)), sp.eye(9))
    cons = [A @ y == E @ g, cp.SOC(Y[:, 0], Y[:, 1:4], axis=1), Gv >> 0, cp.real(cp.trace(Gv)) == 1]
    cpar = cp.Parameter(9)
    prob = cp.Problem(cp.Maximize(cpar @ g), cons)
    res = {'idx': idx, 'solver': solver, 'supports': [], 'status': []}
    t0 = time.time()
    kw = {'eps': 1e-9, 'max_iters': 200000} if solver == 'SCS' else {}
    for B in gellmann():
        for sgn in (1, -1):
            cpar.value = sgn * hvec(B) * np.array([1, 1, 1, 2, 2, 2, 2, 2, 2])  # tr(B G) = c . g
            prob.solve(solver=solver, **kw)
            res['status'].append(prob.status)
            res['supports'].append(None if prob.value is None else float(prob.value))
    # lambda_min maximisation
    t = cp.Variable()
    prob2 = cp.Problem(cp.Maximize(t), cons + [Gv - t * np.eye(3) >> 0])
    prob2.solve(solver=solver, **kw)
    res['lmin_status'] = prob2.status
    res['max_lmin'] = None if prob2.value is None else float(prob2.value)
    vals = [abs(v) for v in res['supports'] if v is not None]
    res['max_abs_support'] = max(vals) if vals else None
    res['time'] = round(time.time() - t0, 1)
    return res


def main():
    solver, outp = sys.argv[1], sys.argv[2]
    rays, bases = library()
    assert len(rays) == 57 and len(bases) == 22
    with open(outp, 'a') as f:
        for s in sys.argv[3:]:
            idx = [int(t) for t in s.split(',')]
            r = run(idx, solver, rays, bases)
            f.write(json.dumps(r) + '\n'); f.flush()
            print(json.dumps({k: r[k] for k in ('idx', 'solver', 'max_abs_support', 'max_lmin', 'lmin_status', 'time')}),
                  set(r['status']), flush=True)


if __name__ == '__main__':
    main()
