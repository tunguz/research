#!/usr/bin/env python3
"""Numerical cross-check of E1-W by a different method: a PRIMAL conic
program built directly from the model definitions in the STEERED convention
(Alice ray a = conj(u)), with no use of the track's duals or POVMs.

W = {G PSD, Tr G = 1 : for every word w, G = sum_k X_{w,k}, X_{w,k} PSD on
conj(u_k)-perp}.  Each X_{w,k} = B_k Y B_k^dag with B_k an orthonormal basis
of the plane and Y a 2x2 Hermitian PSD matrix (one 4-dim second-order cone).
For random Hermitian directions R we maximize and minimize Tr(G R) over W.
W = {I/3} predicts max = min = Tr(R)/3.  Controls: a single word (W large).
Solvers: Clarabel and SCS (cvxpy)."""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import itertools
import numpy as np
import cvxpy as cp
import scipy.sparse as sp

CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved/cert_W.json'
zeta = np.exp(2j * np.pi / 6)
bases_exp = json.load(open(CERT))['bases']          # verified == E57 library by check_W_exact.py
U = [[np.array([zeta ** e for e in v]) / np.sqrt(3) for v in B] for B in bases_exp]


def hco(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def plane_onb(a):
    a = a / np.linalg.norm(a)
    P = np.eye(3) - np.outer(a, a.conj())
    w, V = np.linalg.eigh(P)
    return V[:, 1:]  # eigenvalue-1 eigenvectors


def gens(a):
    B = plane_onb(a)
    b1, b2 = B[:, 0], B[:, 1]
    M1 = np.outer(b1, b1.conj()); M2 = np.outer(b2, b2.conj())
    M3 = np.outer(b1, b2.conj()) + np.outer(b2, b1.conj())
    M4 = 1j * (np.outer(b1, b2.conj()) - np.outer(b2, b1.conj()))
    return np.stack([hco(M1), hco(M2), hco(M3), hco(M4)], axis=1)  # 9x4


def build(words, convention='steered'):
    blocks = []
    for w in words:
        row = []
        for k in range(6):
            u = U[k][w[k]]
            a = u.conj() if convention == 'steered' else u
            row.append(gens(a))
        blocks.append(np.hstack(row))  # 9 x 24
    A = sp.block_diag(blocks).tocsr()  # 9n x 24n
    n = len(words)
    y = cp.Variable(24 * n)
    g = cp.Variable(9)
    cons = [A @ y == cp.hstack([g] * n), g[0] + g[1] + g[2] == 1]
    # SOC per 2x2 block: x1+x2 >= ||(x1-x2, 2zr, 2zi)||
    Y = cp.reshape(y, (4, 6 * n), order='F')
    x1, x2, zr, zi = Y[0, :], Y[1, :], Y[2, :], Y[3, :]
    cons.append(cp.SOC(x1 + x2, cp.vstack([x1 - x2, 2 * zr, 2 * zi])))
    return g, cons


def obj_vec(R):
    return np.array([R[0, 0].real, R[1, 1].real, R[2, 2].real,
                     2 * R[0, 1].real, 2 * R[0, 1].imag, 2 * R[0, 2].real, 2 * R[0, 2].imag,
                     2 * R[1, 2].real, 2 * R[1, 2].imag])


def run(words, label, nR, solver, seed, convention='steered'):
    rng = np.random.default_rng(seed)
    g, cons = build(words, convention)
    out = []
    for t in range(nR):
        X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        R = (X + X.conj().T) / 2
        c = obj_vec(R)
        vals = []
        for sense in (cp.Maximize, cp.Minimize):
            pr = cp.Problem(sense(c @ g), cons)
            try:
                pr.solve(solver=solver)
            except Exception as e:  # noqa
                vals.append(('error', str(e)[:80]))
                continue
            vals.append((pr.status, None if pr.value is None else float(pr.value)))
        pred = float(np.trace(R).real / 3)
        rec = {'label': label, 'solver': solver, 'R': t, 'max': vals[0], 'min': vals[1], 'pred_TrR_over_3': pred}
        if vals[0][1] is not None and vals[1][1] is not None:
            rec['spread'] = vals[0][1] - vals[1][1]
            rec['max_minus_pred'] = vals[0][1] - pred
        out.append(rec)
        print(json.dumps(rec), flush=True)
    return out


if __name__ == '__main__':
    t0 = time.time()
    allw = list(itertools.product(range(3), repeat=6))
    tight = [tuple(t['word']) for t in json.load(open(CERT))['tight']]
    results = []
    # control: one word only (W should be a large set)
    results += run([(0,) * 6], 'control_single_word', 3, 'CLARABEL', 1)
    # 18 orbit words, steered convention and the unconjugated convention
    results += run(tight, 'orbit18_steered', 5, 'CLARABEL', 2)
    results += run(tight, 'orbit18_unconj', 3, 'CLARABEL', 3, convention='u')
    # all 729 words, steered convention, two solvers
    results += run(allw, 'all729_steered', 4, 'CLARABEL', 4)
    results += run(allw, 'all729_steered', 2, 'SCS', 5)
    json.dump({'results': results, 'seconds': time.time() - t0},
              open(sys.argv[1] if len(sys.argv) > 1 else 'primal_W_sdp.json', 'w'), indent=1)
    print('done %.1fs' % (time.time() - t0))
