#!/usr/bin/env python3
"""Positive controls for the W_A-meeting tests: closed sets (any size) that
are feasible at a boundary point of W (diag(.3,.3,.4) or diag(4,3,4)/11) but
NOT at I/3.  Both the track's GProblem test (pool_wtest logic) and the
independent distance test must report 'meets'.  Also records the literal
'any state' counterexample sizes: |hit(v)| for rank-one G = v v^dagger."""
import json
import os
import sys

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_wtest import build, LAND  # noqa: E402
from fl_common import FastCone, GProblem, bool_to_bits  # noqa: E402


def main():
    S, rays, words, slot, sidx, gens, perp_basis = build()
    NWb = len(words)
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    rng = np.random.default_rng(7)
    fI = FastCone(S, np.eye(3))
    pts = {'d334': np.diag([0.3, 0.3, 0.4]) * 3, 'd434': np.diag([4, 3, 4]) / 11 * 3}
    fB = {k: FastCone(S, G) for k, G in pts.items()}
    found = []
    tries = 0
    while len(found) < 6 and tries < 20000:
        tries += 1
        k = int(rng.integers(2, 6))
        E = 0
        for g in rng.choice(S.ng, size=k, replace=False):
            E |= 1 << int(g)
        T = S.closure(E)
        if T == 0:
            continue
        Ecl = S.elig(T)
        for nm, fc in fB.items():
            if fc.feasible(Ecl) and not fI.feasible(Ecl):
                found.append((nm, T, Ecl))
                break
    D33 = np.zeros((3, 3)); D33[2, 2] = 1.0
    WA_U = [[perp_basis(rays[sidx[(x, o)]]) for x, o in enumerate(words[w])] for w in A]
    res = {'tries': tries, 'controls': []}
    for nm, T, Ecl in found:
        P = GProblem(S)
        P.add_cone(Ecl)
        for w in A:
            P.add_word(w)
        st, G, obj, sol = P.solve(D=D33)
        # independent distance
        Tb = np.zeros(NWb, dtype=bool)
        x = T
        while x:
            low = x & -x
            Tb[low.bit_length() - 1] = True
            x ^= low
        elig = [g for g in gens if np.all(g[2][Tb])]
        cons = []
        expr = 0
        Lg = [g for g in elig if g[0] == 'L']
        if Lg:
            cc = cp.Variable(len(Lg), nonneg=True)
            expr = expr + sum(cc[q] * np.outer(g[1], g[1].conj()) for q, g in enumerate(Lg))
        for g in elig:
            if g[0] == 'P':
                X = cp.Variable((2, 2), hermitian=True)
                cons.append(X >> 0)
                U = perp_basis(g[1])
                expr = expr + U @ X @ U.conj().T
        Gv = cp.Variable((3, 3), hermitian=True)
        Hv = cp.Variable((3, 3), hermitian=True)
        cons += [Gv == expr, cp.real(cp.trace(Gv)) == 1, cp.real(cp.trace(Hv)) == 1]
        for Us in WA_U:
            acc = 0
            for U in Us:
                Y = cp.Variable((2, 2), hermitian=True)
                cons.append(Y >> 0)
                acc = acc + U @ Y @ U.conj().T
            cons.append(Hv == acc)
        pr = cp.Problem(cp.Minimize(cp.norm(Gv - Hv, 'fro')), cons)
        pr.solve(solver='CLARABEL')
        rec = {'feasible_at': nm, 'size': int(Tb.sum()), 'track_GProblem_status': st,
               'track_G33min': float(obj) if 'Solved' in st else None, 'indep_dW': float(pr.value)}
        res['controls'].append(rec)
        print(rec, flush=True)
    # rank-one states: sizes of hit(v) for special lines (single trivial setting)
    hs = sorted({int(g[2].sum()) for g in gens if g[0] == 'L'}, reverse=True)
    res['rank_one_state_single_setting_sizes'] = hs
    json.dump(res, open(os.path.join(HERE, 'controls.json'), 'w'), indent=1)
    print(res['rank_one_state_single_setting_sizes'])


if __name__ == '__main__':
    main()
