#!/usr/bin/env python3
"""Verifier N4 (numerical): is the pair {w, w'} co-excludable by one Bob POVM at some G in
the exact W (all 243 single-word constraints), for e57 [0,10,11,12,16]?  Same pair cone as
pairs_robust.py; W constraints as in wshape.build.  Also reports max over such G of the
distance score (min residual) via feasibility status from Clarabel and SCS.
Usage: python -B pair_on_W.py w1 w2 OUT.json   (words as e.g. 0,2,2,2,0)"""
import json
import os
import sys

os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_check as E  # noqa: E402
from wshape import build, perp_basis  # noqa: E402

LIB, IDX = 'e57', [0, 10, 11, 12, 16]


def main():
    w = [int(s) for s in sys.argv[1].split(',')]
    w2 = [int(s) for s in sys.argv[2].split(',')]
    out = sys.argv[3]
    rays, bases = E.library(LIB)
    al = [[np.array([E.cfloat(x) for x in rays[k]]) for k in bases[b]] for b in IDX]
    al = [[a / np.linalg.norm(a) for a in B] for B in al]
    m = len(IDX)
    lines = []
    for x in range(m):
        for y in range(x, m):          # same-setting pairs included (their perpendicular is the third ray)
            for a in al[x]:
                for b in al[y]:
                    if a is b:
                        continue
                    v = np.conj(np.cross(a, b))
                    if np.linalg.norm(v) < 1e-9:
                        continue
                    v = v / np.linalg.norm(v)
                    if not any(abs(abs(np.vdot(v, u)) - 1) < 1e-9 for u in lines):
                        lines.append(v)
    hitw = lambda v, ww: any(abs(np.vdot(al[x][ww[x]], v)) < 1e-9 for x in range(m))
    L = [v for v in lines if hitw(v, w) and hitw(v, w2)]
    common = [x for x in range(m) if w[x] == w2[x]]
    res = {'lib': LIB, 'idx': IDX, 'pair': [w, w2], 'n_common_lines': len(L), 'common_settings': common}
    for solver in ('CLARABEL', 'SCS'):
        G, cons, nw = build(LIB, IDX)
        terms = []
        if L:
            c = cp.Variable(len(L), nonneg=True)
            terms += [c[q] * np.outer(L[q], L[q].conj()) for q in range(len(L))]
        for x in common:
            Q = cp.Variable((2, 2), hermitian=True)
            cons.append(Q >> 0)
            U = perp_basis(al[x][w[x]])
            terms.append(U @ Q @ U.conj().T)
        cons.append(G == sum(terms))
        prob = cp.Problem(cp.Minimize(0), cons)
        kw = dict(eps_abs=1e-7, eps_rel=1e-7, max_iters=100000) if solver == 'SCS' else {}
        prob.solve(solver=solver, **kw)
        res[solver] = prob.status
        print(solver, prob.status, flush=True)
    json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
