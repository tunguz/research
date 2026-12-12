#!/usr/bin/env python3
"""Verifier N4 (numerical, independent formulation): shape of
W = {G >= 0, tr G = 1 : G in K(w) for every word w},  K(w) = sum_x PSD(a_x^perp),
via CVXPY with complex Hermitian 2x2 PSD blocks Q_{w,x} (G = sum_x U_x Q_{w,x} U_x^dag,
U_x an orthonormal basis of a_x^perp).  Solver: SCS (track N used Clarabel called
directly with a real SOC formulation) and optionally CLARABEL through CVXPY.

Reports: max lambda_min(G) over W (is I/3 in W?), and the support function
max/min tr(B G) over W for the 8 Gell-Mann matrices B (16 directions).

Usage: python -B wshape.py LIB i,j,k,l,m[,n] SOLVER OUT.json
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
import cvxpy as cp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exact_check as E


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def perp_basis(a):
    a = a / np.linalg.norm(a)
    u, s, vh = np.linalg.svd(a.conj().reshape(1, 3))
    U = vh[1:].conj().T          # 3x2, columns orthonormal and orthogonal to a
    assert np.abs(a.conj() @ U).max() < 1e-12
    return U


def build(lib, idx):
    rays, bases = E.library(lib)
    al = [[np.array([E.cfloat(x) for x in rays[k]]) for k in bases[b]] for b in idx]
    Us = [[perp_basis(a) for a in B] for B in al]
    m = len(idx)
    words = list(itertools.product(range(3), repeat=m))
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    Qs = {}
    for w in words:
        terms = []
        for x in range(m):
            key = (x, w[x])
            Q = cp.Variable((2, 2), hermitian=True)
            cons.append(Q >> 0)
            U = Us[x][w[x]]
            terms.append(U @ Q @ U.conj().T)
        cons.append(G == sum(terms))
    return G, cons, len(words)


def main():
    lib, sidx, solver, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    idx = [int(t) for t in sidx.split(',')]
    t0 = time.time()
    G, cons, nw = build(lib, idx)
    kw = {}
    if solver == 'SCS':
        eps = float(os.environ.get('SCS_EPS', '1e-9'))
        kw = dict(eps_abs=eps, eps_rel=eps, max_iters=200000)
        res_eps = eps
    res = {'lib': lib, 'idx': idx, 'solver': solver, 'nwords': nw}
    # max lambda_min
    t = cp.Variable()
    prob = cp.Problem(cp.Maximize(t), cons + [G - t * np.eye(3) >> 0])
    prob.solve(solver=solver, **kw)
    res['max_lambda_min'] = {'status': prob.status, 'value': None if t.value is None else float(t.value)}
    if G.value is not None:
        res['max_lambda_min']['G'] = [[[float(np.real(z)), float(np.imag(z))] for z in row] for row in G.value]
    print(lib, idx, 'max lambda_min', prob.status, t.value, '%.1fs' % (time.time() - t0), flush=True)
    sup = []
    for k, B in enumerate(gellmann()):
        for sgn in (1, -1):
            prob = cp.Problem(cp.Maximize(sgn * cp.real(cp.trace(B @ G))), cons)
            try:
                prob.solve(solver=solver, **kw)
                v = None if prob.value is None else float(prob.value)
                st = prob.status
            except Exception as ex:
                v, st = None, 'error: %s' % ex
            sup.append({'gm': k, 'sign': sgn, 'status': st, 'support': v})
            print('  gm', k, sgn, st, v, '%.1fs' % (time.time() - t0), flush=True)
    res['supports'] = sup
    vals = [s['support'] for s in sup if s['support'] is not None]
    res['max_support'] = max(vals) if vals else None
    res['time_s'] = time.time() - t0
    json.dump(res, open(out, 'w'), indent=1)
    print('done', lib, idx, 'max support', res['max_support'], '%.1fs' % res['time_s'], flush=True)


if __name__ == '__main__':
    main()
