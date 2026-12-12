#!/usr/bin/env python3
"""Verifier N4 (numerical): is a FIXED G in W?  Solves
   r* = min r  s.t.  || G - sum_x U_x Q_{w,x} U_x^dag ||_F <= r  for every word w,
                     Q_{w,x} >= 0 (2x2 Hermitian),
so r* ~ 0 iff every word is excludable at G (G in W, up to solver accuracy).
Also: max lambda_min over W (W nonempty test) with the same formulation.
Usage: python -B wpoint.py LIB idx SOLVER OUT.json g0,g1,g2 [g0,g1,g2 ...]   (diagonal G, normalised)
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
from wshape import perp_basis


def setup(lib, idx):
    rays, bases = E.library(lib)
    al = [[np.array([E.cfloat(x) for x in rays[k]]) for k in bases[b]] for b in idx]
    Us = [[perp_basis(a) for a in B] for B in al]
    words = list(itertools.product(range(3), repeat=len(idx)))
    return Us, words


def resid_at(Us, words, G0, solver):
    r = cp.Variable(nonneg=True)
    cons = []
    for w in words:
        terms = []
        for x in range(len(w)):
            Q = cp.Variable((2, 2), hermitian=True)
            cons.append(Q >> 0)
            U = Us[x][w[x]]
            terms.append(U @ Q @ U.conj().T)
        D = G0 - sum(terms)
        cons.append(cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2) <= r)
    prob = cp.Problem(cp.Minimize(r), cons)
    prob.solve(solver=solver)
    return prob.status, float(r.value) if r.value is not None else None


def maxlmin(Us, words, solver):
    G = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [G >> 0, cp.real(cp.trace(G)) == 1, G - t * np.eye(3) >> 0]
    for w in words:
        terms = []
        for x in range(len(w)):
            Q = cp.Variable((2, 2), hermitian=True)
            cons.append(Q >> 0)
            U = Us[x][w[x]]
            terms.append(U @ Q @ U.conj().T)
        cons.append(G == sum(terms))
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=solver)
    return prob.status, (float(t.value) if t.value is not None else None), (None if G.value is None else G.value)


def main():
    lib, sidx, solver, out = sys.argv[1:5]
    idx = [int(s) for s in sidx.split(',')]
    pts = [[float(v) for v in s.split(',')] for s in sys.argv[5:]]
    t0 = time.time()
    Us, words = setup(lib, idx)
    res = {'lib': lib, 'idx': idx, 'solver': solver, 'nwords': len(words), 'points': []}
    st, t, G = maxlmin(Us, words, solver)
    res['max_lambda_min'] = {'status': st, 'value': t,
                             'G': None if G is None else [[[float(z.real), float(z.imag)] for z in row] for row in G]}
    print('max lambda_min', st, t, '%.1fs' % (time.time() - t0), flush=True)
    if G is not None:
        print(np.round(G, 6), flush=True)
    for p in pts:
        g = np.array(p) / sum(p)
        st, r = resid_at(Us, words, np.diag(g).astype(complex), solver)
        res['points'].append({'diag': list(g), 'status': st, 'max_resid': r})
        print('G = diag', np.round(g, 6), st, 'max residual', r, '%.1fs' % (time.time() - t0), flush=True)
    res['time_s'] = time.time() - t0
    json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
