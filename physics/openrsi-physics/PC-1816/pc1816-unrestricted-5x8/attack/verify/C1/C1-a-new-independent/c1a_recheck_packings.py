#!/usr/bin/env python3
"""Re-solve every pair of the 9-word packings found by c1a_povm_pairs.py with a
second solver (SCS, residual formulation) and report solver status, to guard
against 'optimal_inaccurate' Clarabel solves misclassifying a pair.  NUMERICAL.
Usage: python -u -B c1a_recheck_packings.py OUT_JSON PAIRS_JSON [PAIRS_JSON ...]
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np
import cvxpy as cp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import c1a_verify as V
from c1a_povm_pairs import null_bil


def residual(w1, w2, U, solver):
    common = sorted(set(w1) & set(w2))
    planes = [np.array(null_bil([U[r]])).T for r in common]
    lines = [null_bil([U[a], U[b]])[0] for a in w1 for b in w2 if a != b]
    lam = cp.Variable(len(lines), nonneg=True)
    Qs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    expr = sum(lam[i] * np.outer(l, l.conj()) for i, l in enumerate(lines))
    for Q, B in zip(Qs, planes):
        expr = expr + B @ Q @ B.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3), 'fro')), [Q >> 0 for Q in Qs])
    if solver == 'SCS':
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    else:
        prob.solve(solver=cp.CLARABEL)
    return float(prob.value), prob.status


def main(out, files):
    rays, H, Bz, bases = V.build_library()
    U = [V.cvec(r) / np.linalg.norm(V.cvec(r)) for r in rays]
    rep = {}
    for f in files:
        for s, r in json.load(open(f)).items():
            P = r['packing_words_rays']
            vals = []
            for w1, w2 in itertools.combinations(P, 2):
                a, sa = residual(w1, w2, U, 'SCS')
                b, sb = residual(w1, w2, U, 'CLARABEL')
                vals.append((a, sa, b, sb))
            rep[s] = {'n_pairs': len(vals),
                      'min_residual_scs': min(v[0] for v in vals),
                      'min_residual_clarabel': min(v[2] for v in vals),
                      'statuses_scs': sorted({v[1] for v in vals}),
                      'statuses_clarabel': sorted({v[3] for v in vals}),
                      'all_pairs_separated_both': all(v[0] > 1e-3 and v[2] > 1e-3 for v in vals)}
            print(s, rep[s], flush=True)
    json.dump(rep, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2:])
