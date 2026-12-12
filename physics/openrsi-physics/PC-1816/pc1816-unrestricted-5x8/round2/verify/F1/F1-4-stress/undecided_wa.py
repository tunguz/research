#!/usr/bin/env python3
"""Re-decide whether the feasibility region R(T) = {G : Tr G = 1, G in cone(elig T)}
meets W_A (108 word cones) for the closed >= 600 orbits that pool_wtest left
undecided (5 InsufficientProgress, 2 AlmostSolved), plus controls.
Formulation (cvxpy, complex Hermitian variables, independent of fl_common.GProblem):
   min || G1 - G2 ||_F   s.t.  G1 in cone(elig T), Tr G1 = 1,
                               G2 in K(w) for all w in A, Tr G2 = 1.
Solved with SCS and Clarabel.  distance ~ 0 -> meets, clearly > 0 -> disjoint.
Generators (lines/planes/masks) are taken from fl_common.Setup (verified elsewhere
to match an independent rebuild); the cone/SDP formulation is new.
Usage: undecided_wa.py out.json"""
import json
import os
import sys
import time

import numpy as np

os.environ.setdefault('OMP_NUM_THREADS', '1')
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
sys.path.insert(0, LAND)
import cvxpy as cp  # noqa: E402
from fl_common import Setup, NW, bool_to_bits  # noqa: E402


def word_planes(S, w):
    C = S.C
    out = []
    for x, o in enumerate(S.words[w]):
        s = C.slot.index((x, o))
        a = C.rays[s]
        h = [h for h, c_ in enumerate(S.plane_rays) if abs(abs(np.vdot(c_, a)) - 1) < 1e-8]
        assert len(h) == 1
        out.append(h[0])
    return out


def cone_expr(S, E, cons):
    gl = [g for g in range(S.ng) if (E >> g) & 1]
    terms = []
    for g in gl:
        if g < S.nl:
            v = S.lines[g]
            c = cp.Variable(nonneg=True)
            terms.append(c * np.outer(v, v.conj()))
        else:
            U = S.planes[g - S.nl]
            X = cp.Variable((2, 2), hermitian=True)
            cons.append(X >> 0)
            terms.append(U @ X @ U.conj().T)
    return sum(terms)


def solve_dist(S, E, A, solver):
    cons = []
    G1 = cone_expr(S, E, cons)
    G2 = cp.Variable((3, 3), hermitian=True)
    for w in A:
        terms = []
        for h in word_planes(S, w):
            U = S.planes[h]
            Y = cp.Variable((2, 2), hermitian=True)
            cons.append(Y >> 0)
            terms.append(U @ Y @ U.conj().T)
        cons.append(G2 == sum(terms))
    cons += [cp.real(cp.trace(G1)) == 1, cp.real(cp.trace(G2)) == 1]
    prob = cp.Problem(cp.Minimize(cp.norm(G1 - G2, 'fro')), cons)
    t0 = time.time()
    try:
        if solver == 'SCS':
            prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000, verbose=False)
        else:
            prob.solve(solver=cp.CLARABEL, verbose=False, max_iter=500, tol_gap_abs=1e-10, tol_gap_rel=1e-10,
                       tol_feas=1e-10)
    except Exception as ex:  # noqa: BLE001
        return {'solver': solver, 'error': str(ex)[:200]}
    val = prob.value
    G = None
    if G2.value is not None:
        G = G2.value
    return {'solver': solver, 'status': prob.status, 'dist': None if val is None else float(val),
            'G2_eig': None if G is None else np.linalg.eigvalsh(G).tolist(),
            'G2_diag': None if G is None else np.real(np.diag(G)).tolist(), 't': round(time.time() - t0, 1)}


def main():
    out = sys.argv[1]
    S = Setup()
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    wt = {}
    for line in open(os.path.join(LAND, 'pool600_wtest.jsonl')):
        r = json.loads(line)
        wt[r['i']] = r
    targets = [i for i in wt if wt[i].get('meetsW') is None]
    controls_true = [795, 127]
    controls_false = [i for i in sorted(wt, key=lambda i: -sizes[i]) if wt[i].get('meetsW') is False][:2]
    res = []
    for kind, lst in (('undecided', targets), ('control_meetsW_true', controls_true), ('control_meetsW_false', controls_false)):
        for i in lst:
            T = bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool))
            E = S.elig(T)
            r = {'kind': kind, 'i': int(i), 'size': int(sizes[i]), 'orig_meetsW': wt[i].get('meetsW'),
                 'orig_status': wt[i].get('status'), 'gens': S.gen_list(E)}
            r['runs'] = [solve_dist(S, E, A, 'SCS'), solve_dist(S, E, A, 'CLARABEL')]
            res.append(r)
            print(json.dumps(r), flush=True)
            json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
