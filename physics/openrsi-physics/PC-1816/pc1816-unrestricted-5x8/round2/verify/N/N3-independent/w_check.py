#!/usr/bin/env python3
"""Independent check of W = {I/3} for E57 [10,11,12,14,16,19] (verifier N3).

W_S = {G >= 0, tr G = 1 : G in sum_x PSD(a_{x,w_x}^perp) for every w in S}.
W = W_S for S = all 729 words, and W is contained in W_S for any subset S.
Formulation (different from the track's direct-Clarabel SOC model): CVXPY
complex Hermitian 2x2 PSD variables Y_{w,x}, G = sum_x U Y U^dag per word,
support functions h(X) = max tr(X G) over Gell-Mann directions +-lambda_k and
random traceless directions.  Solvers: Clarabel and SCS via CVXPY.
Also: I/3 in W, checked word by word (SDP margin test).
NUMERICAL.  Usage: w_check.py out.json [nsub] [seed]
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402
from milp_price import plane_basis  # noqa: E402


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex)
            M[i, j] = M[j, i] = 1
            L.append(M)
            M = np.zeros((3, 3), complex)
            M[i, j] = -1j
            M[j, i] = 1j
            L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def build(C, S, U):
    G = cp.Variable((3, 3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    for wi in S:
        w = C.words[wi]
        acc = 0
        for x in range(C.m):
            Y = cp.Variable((2, 2), hermitian=True)
            cons.append(Y >> 0)
            Ux = U[(x, w[x])]
            acc = acc + Ux @ Y @ Ux.conj().T
        cons.append(acc == G)
    Xp = cp.Parameter((3, 3), hermitian=True)
    prob = cp.Problem(cp.Maximize(cp.real(cp.trace(Xp @ G))), cons)
    return prob, Xp, G


def word_at_I(C, U, w):
    """max t s.t. I = sum_x U Y_x U^dag, Y_x >= t I  (t >= 0 <=> w excludable at I with margin)"""
    t = cp.Variable()
    Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(C.m)]
    acc = sum(U[(x, w[x])] @ Ys[x] @ U[(x, w[x])].conj().T for x in range(C.m))
    cons = [acc == np.eye(3)] + [Y - t * np.eye(2) >> 0 for Y in Ys]
    p = cp.Problem(cp.Maximize(t), cons)
    p.solve(solver='CLARABEL')
    return float(p.value) if p.value is not None else None, p.status


if __name__ == '__main__':
    outp = sys.argv[1]
    nsub = int(sys.argv[2]) if len(sys.argv) > 2 else 729
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    C = geom.Config([10, 11, 12, 14, 16, 19])
    U = {C.slot[s]: plane_basis(C.rayf[s]) for s in range(len(C.rays))}
    rng = np.random.default_rng(seed)
    S = list(range(C.nw)) if nsub >= C.nw else sorted(rng.choice(C.nw, nsub, replace=False).tolist())
    out = {'nsub': len(S), 'seed': seed, 'label': 'numerical'}
    # (a) I/3 in W: margins of all 729 words at I
    t0 = time.time()
    margins = []
    for w in C.words:
        mval, st = word_at_I(C, U, w)
        margins.append(mval)
    out['I_word_margin_min'] = float(min(margins))
    out['I_word_margin_max'] = float(max(margins))
    out['I_all_words_excludable'] = bool(min(margins) > -1e-7)
    out['time_I'] = round(time.time() - t0, 1)
    print(json.dumps(out), flush=True)
    json.dump(out, open(outp, 'w'), indent=1)
    # (b) support functions
    t0 = time.time()
    prob, Xp, G = build(C, S, U)
    dirs = []
    for L in gellmann():
        dirs += [('+gm', L), ('-gm', -L)]
    for k in range(12):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        A = A + A.conj().T
        A = A - np.trace(A).real / 3 * np.eye(3)
        A = A / np.linalg.norm(A)
        dirs.append(('rand', A))
    res = {}
    for solver in ('CLARABEL', 'SCS'):
        vals = []
        Gs = []
        for name, X in dirs:
            Xp.value = X
            try:
                if solver == 'SCS':
                    prob.solve(solver='SCS', eps=1e-9, max_iters=200000)
                else:
                    prob.solve(solver='CLARABEL')
                vals.append(float(prob.value))
                Gs.append(np.real_if_close(G.value).tolist() if G.value is not None else None)
            except Exception as e:  # noqa: BLE001
                vals.append(None)
                Gs.append(repr(e))
        res[solver] = {'supports': vals, 'max_abs_support': float(max(abs(v) for v in vals if v is not None)),
                       'status_last': prob.status}
        out['support_' + solver] = res[solver]
        out['time_support'] = round(time.time() - t0, 1)
        print(json.dumps({'solver': solver, 'max_abs_support': res[solver]['max_abs_support'],
                          't': out['time_support']}), flush=True)
        json.dump(out, open(outp, 'w'), indent=1)
    json.dump(out, open(outp, 'w'), indent=1)
