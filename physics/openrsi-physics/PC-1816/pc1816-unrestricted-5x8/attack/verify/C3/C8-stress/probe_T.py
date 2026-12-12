#!/usr/bin/env python3
"""Probe a word set T at a state G for eis21_23:S5 (or any config):
  * the track's own feasibility test (povm_check.Cone.feasible, Clarabel)
  * the max-margin separation value s (c8_lib.Gens.margin)
  * depth t* = max t s.t. G - t*I in cone(E(T))  (t* >= 0 <=> feasible;
    t* > 0 <=> G interior), solved with Clarabel and SCS
  * an explicit primal decomposition G = sum c_l l l* + sum U X U* (Clarabel,
    least-squares residual) with residual and min eigenvalues, and the Bob
    POVM it defines (b_k = G^{-1/2} c_k), checked to sum to I and to exclude
    every word of T (zero probability for some Alice outcome of each word).
Usage: python -B probe_T.py NAME STATE(I|W) w1,w2,... OUTJSON"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def depth(gens, E, G, solver):
    import cvxpy as cp
    Ls = [g for g in range(gens.nl) if (E >> g) & 1]
    Ps = [g - gens.nl for g in range(gens.nl, gens.ng) if (E >> g) & 1]
    t = cp.Variable()
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls:
        expr = expr + sum(c[q] * np.outer(gens.lines[g], gens.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps):
        U = gens.planes[p]
        expr = expr + U @ X @ U.conj().T
    cons = [expr == G - t * np.eye(3)] + [X >> 0 for X in Xs] + [t <= 1]
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=getattr(cp, solver))
    return prob.status, (None if t.value is None else float(t.value))


def primal(gens, E, G):
    import cvxpy as cp
    Ls = [g for g in range(gens.nl) if (E >> g) & 1]
    Ps = [g - gens.nl for g in range(gens.nl, gens.ng) if (E >> g) & 1]
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls:
        expr = expr + sum(c[q] * np.outer(gens.lines[g], gens.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps):
        U = gens.planes[p]
        expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), [X >> 0 for X in Xs])
    prob.solve(solver=cp.CLARABEL)
    vecs = []
    if Ls:
        for q, g in enumerate(Ls):
            if c.value[q] > 1e-9:
                vecs.append(np.sqrt(c.value[q]) * gens.lines[g])
    for X, p in zip(Xs, Ps):
        Xv = (X.value + X.value.conj().T) / 2
        ev, V = np.linalg.eigh(Xv)
        for k in range(2):
            if ev[k] > 1e-9:
                vecs.append(np.sqrt(ev[k]) * (gens.planes[p] @ V[:, k]))
    return prob.status, float(prob.value), vecs, (None if c is None else c.value.tolist()), [np.linalg.eigvalsh((X.value + X.value.conj().T) / 2).tolist() for X in Xs], Ls, Ps


def main():
    import povm_check as PC
    nm, state, Ts, outp = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    T = [int(x) for x in Ts.split(',')]
    al = L.load_cfg(nm)
    C = L.FC.Config(al)
    r = L.load_res(nm)
    G = np.eye(3, dtype=complex) if state == 'I' else L.wpoint_G(r)
    cone = PC.Cone(C, None if state == 'I' else G)
    Etrack = L.RE.elig_of_set(cone, sum(1 << w for w in T))
    gens = L.Gens(al, G)
    E = gens.E_of(T)
    out = {'name': nm, 'state': state, 'T': T, 'words': [list(C.words[w]) for w in T]}
    out['track_feasible'] = bool(cone.feasible(Etrack))
    out['n_track_generators'] = bin(Etrack).count('1')
    out['n_my_generators'] = bin(E).count('1')
    out['my_lines'] = [g for g in range(gens.nl) if (E >> g) & 1]
    out['my_planes'] = [g - gens.nl for g in range(gens.nl, gens.ng) if (E >> g) & 1]
    out['margin'] = gens.margin(E)
    out['depth_clarabel'] = depth(gens, E, G, 'CLARABEL')
    try:
        out['depth_scs'] = depth(gens, E, G, 'SCS')
    except Exception as e:
        out['depth_scs'] = repr(e)
    st, res, vecs, cval, xev, Ls, Ps = primal(gens, E, G)
    out['primal_status'] = st
    out['primal_residual_fro'] = res
    out['primal_line_coeffs'] = cval
    out['primal_plane_eigs'] = xev
    # Bob POVM b_k = G^{-1/2} c_k (Lambda^{-1} c with G = Lambda^2 diagonal-ish)
    ev, V = np.linalg.eigh(G)
    Gmh = V @ np.diag(ev ** -0.5) @ V.conj().T
    bs = [Gmh @ v for v in vecs]
    S = sum(np.outer(b, b.conj()) for b in bs)
    out['povm_sum_minus_I_fro'] = float(np.linalg.norm(S - np.eye(3)))
    out['n_povm_elements'] = len(bs)
    # exclusion check in the steering picture: p(a,b) = |<b, Lambda conj(phi)>|^2 = |<c, a>|^2 with c = G^{1/2} b
    worst = 0.0
    for w in T:
        ok_all = True
        for v in vecs:
            # some Alice ray of w orthogonal to c = v
            best = min(abs(np.vdot(al[x][w_x] / np.linalg.norm(al[x][w_x]), v / np.linalg.norm(v))) for x, w_x in enumerate(C.words[w]))
            worst = max(worst, best)
    out['max_over_elements_min_overlap'] = worst
    json.dump(out, open(outp, 'w'), indent=1, default=str)
    print(json.dumps(out, default=str)[:3000])


if __name__ == '__main__':
    main()
