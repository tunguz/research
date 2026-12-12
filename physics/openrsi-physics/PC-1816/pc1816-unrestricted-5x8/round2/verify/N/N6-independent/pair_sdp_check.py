#!/usr/bin/env python3
"""Exact-cone (SDP) test of the heaviest relaxed-feasible set found by bottomup_check.py
for [10,11,13,14,16,18,19]: is I in cone{vv^dag: compatible lines} + sum PSD(a^perp)?
(the bottom-up search used a polyhedral OUTER approximation of PSD(a^perp)).
Also reports the max mu(T) restricted to sets passing the exact SDP test among the
relaxed-feasible pairs (diagnostic only).  Usage: pair_sdp_check.py bottomup.json out.json"""
import json, os, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import cvxpy as cp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover_check_t as CC

def sdp_feasible(C, gens, solver):
    Ls = [g for g in gens if g < C.nl]; Ps = [g - C.nl for g in gens if g >= C.nl]
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls:
        expr = expr + sum(c[q] * np.outer(C.lines[g], C.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps):
        a = C.distinct[p]
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        expr = expr + U @ X @ U.conj().T
    t = cp.Variable()
    cons = [X >> 0 for X in Xs] + [cp.abs(expr - np.eye(3)) <= t] if False else [X >> 0 for X in Xs]
    # minimise the distance to I (feasible iff ~0)
    prob = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3), 'fro')), cons)
    prob.solve(solver=solver)
    return prob.value

b = json.load(open(sys.argv[1]))
C = CC.Config(b['idx'])
widx = {tuple(w): i for i, w in enumerate(C.words)}
T = [widx[tuple(w)] for w in b['best_set_words']]
comp = C.masks[:, T].all(axis=1)
gens = [int(g) for g in np.where(comp)[0]]
res = {'idx': b['idx'], 'T_words': b['best_set_words'], 'n_lines': sum(1 for g in gens if g < C.nl),
       'n_planes': sum(1 for g in gens if g >= C.nl), 'relaxed_lp_feasible': bool(C.feasible(gens))}
for s in ('CLARABEL', 'SCS'):
    res['exact_cone_distance_' + s] = float(sdp_feasible(C, gens, s))
json.dump(res, open(sys.argv[2], 'w'), indent=1)
print(res)
