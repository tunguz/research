#!/usr/bin/env python3
"""Re-examine generator sets E whose 'infeasible' verdict (track oracle) could
not be confirmed by a dual certificate: test I in cone(E) by (a) SCS primal,
(b) min ||sum - I||_F over the cone (Clarabel), (c) the dual margin again."""
import json, sys
import numpy as np
import warnings; warnings.filterwarnings('ignore')
import robust_oracle as RO
from common import Config, PC, alice_from
import cvxpy as cp

for fn in sys.argv[1:]:
    for l in open(fn):
        r = json.loads(l)
        if not r['overturned_examples']:
            continue
        C = Config(alice_from(r['lib'], r['idx']))
        cone = PC.Cone(C, None)
        for es, m in r['overturned_examples']:
            E = int(es)
            idx = [g for g in range(len(cone.masks)) if (E >> g) & 1]
            Ls = [g for g in idx if g < cone.nl]; Ps = [g - cone.nl for g in idx if g >= cone.nl]
            c = cp.Variable(len(Ls), nonneg=True) if Ls else None
            Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
            expr = 0
            if Ls:
                expr = expr + sum(c[q] * np.outer(cone.lines[g], cone.lines[g].conj()) for q, g in enumerate(Ls))
            for X, p in zip(Xs, Ps):
                U = cone.planes[p]; expr = expr + U @ X @ U.conj().T
            out = {}
            for solver in ('CLARABEL', 'SCS'):
                prob = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + [X >> 0 for X in Xs])
                try:
                    prob.solve(solver=getattr(cp, solver)); out[solver] = prob.status
                except Exception as e:
                    out[solver] = 'EXC ' + repr(e)[:80]
            prob = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3), 'fro')), [X >> 0 for X in Xs])
            try:
                prob.solve(solver=cp.CLARABEL); dist = prob.value
            except Exception as e:
                dist = 'EXC ' + repr(e)[:80]
            span = [cone.lines[g] for g in Ls] + [v for p in Ps for v in cone.planes[p].T]
            rk = np.linalg.matrix_rank(np.array(span), tol=1e-8) if span else 0
            print(r['idx'], 'E has', len(Ls), 'lines', len(Ps), 'planes', 'rank', rk, 'primal', out, 'min dist', dist,
                  'dual margin again', RO.dual_margin(cone, E), flush=True)
