#!/usr/bin/env python3
"""Admissible marginals W for a configuration (any shared state).

W = {G >= 0, tr G = 1 : every Alice word w is excludable, i.e.
      G in sum_x PSD(a_{x,w_x}^perp)}.
A perfect game at a state with Alice-side marginal G (in the steering
picture of search/povm_check.Cone) requires G in W.  Schmidt rank <= 2 gives
no pseudo-telepathy, so we need lambda_min(G) > 0.

max_lmin(alice): maximise t s.t. G in W, G >= t I   (SDP, numerical).
Also returns Astra's necessary amplitude ratios for the optimiser.
"""
import os
import sys
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402

warnings.filterwarnings('ignore')


def plane_basis(a):
    _, _, vh = np.linalg.svd(np.asarray(a).conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def build_W(C, words=None):
    import cvxpy as cp
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    planes = {C.slot[s]: plane_basis(a) for s, a in enumerate(C.rays)}
    for w in (C.words if words is None else words):
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(C.m)]
        acc = 0
        for x, Y in enumerate(Ys):
            U = planes[(x, w[x])]
            acc = acc + U @ Y @ U.conj().T
        cons += [acc == G] + [Y >> 0 for Y in Ys]
    return G, cons


def max_lmin(alice, solver='CLARABEL', words=None):
    """words: optional subset of words (a relaxation: infeasible => W empty)."""
    import cvxpy as cp
    C = FC.Config(alice)
    G, cons = build_W(C, words)
    t = cp.Variable()
    prob = cp.Problem(cp.Maximize(t), cons + [G - t * np.eye(3) >> 0])
    try:
        prob.solve(solver=getattr(cp, solver))
    except Exception as e:
        return {'status': 'error ' + repr(e)}
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return {'status': prob.status}
    Gv = G.value
    Gv = (Gv + Gv.conj().T) / 2
    ev = np.sort(np.linalg.eigvalsh(Gv))[::-1]
    amp = np.sqrt(np.maximum(ev, 0))
    return {'status': prob.status, 'tmax': float(t.value), 'G': [[[float(z.real), float(z.imag)] for z in row] for row in Gv],
            'eig': ev.tolist(), 'amp_ratio_s3_s1': float(amp[2] / amp[0]) if amp[0] > 0 else None,
            'dist_from_I3': float(np.linalg.norm(Gv - np.eye(3) / 3))}


def contains_I(alice):
    """Is G = I/3 in W?  (equivalently: every word excludable at the max. ent. state)"""
    import cvxpy as cp
    C = FC.Config(alice)
    G, cons = build_W(C)
    prob = cp.Problem(cp.Minimize(cp.norm(G - np.eye(3) / 3, 'fro')), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, prob.value
