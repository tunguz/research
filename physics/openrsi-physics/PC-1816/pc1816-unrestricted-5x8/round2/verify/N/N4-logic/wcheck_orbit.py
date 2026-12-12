#!/usr/bin/env python3
"""Independent NUMERICAL check of W for one configuration (own formulation, not
track N's core.py).  W = {G >= 0, Tr G = 1 : for every word w, G = sum_x P_x with
P_x >= 0 supported on a_x^perp} (single-word exclusion: every nonzero rank-one
term must annihilate some ray of w).  Rays = library vectors (steered rays), as
in round one and track N; W-emptiness is invariant under global conjugation.

Each P = B X B^dag with B an orthonormal 3x2 basis of a^perp and X = [[p, z],
[conj z, q]] >= 0, written as the second-order cone ||(p-q, 2Re z, 2Im z)|| <= p+q.
Solves: max lambda_min(G); min/max of G00-G11, G00-G22; max |Re/Im G_ij| (ij offdiag),
and the feasibility of G = I/3.
Usage: python wcheck_orbit.py e57 1,4,11,12,16,17 out.json
"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import scipy.sparse as sp  # noqa: E402
import cvxpy as cp  # noqa: E402

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS  # noqa: E402


def herm_to_vec(M):
    """Hermitian 3x3 -> 9 reals: diag(3), Re offdiag (01,02,12), Im offdiag (01,02,12)."""
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 2].real, M[1, 2].real,
                     M[0, 1].imag, M[0, 2].imag, M[1, 2].imag])


def perp_basis(a):
    a = a / np.linalg.norm(a)
    u, s, vh = np.linalg.svd(a.reshape(1, 3).conj())
    B = vh[1:].conj().T          # columns orthonormal, orthogonal to a (a^dag B = 0)
    assert np.allclose(a.conj() @ B, 0, atol=1e-12)
    return B


def main():
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    outp = sys.argv[3]
    rays = LS.library(lib)
    bases = LS.bases_of(rays)
    alice = [[np.array(rays[k]) for k in bases[b]] for b in idx]
    m = len(alice)
    # basis matrices for each ray
    gen = {}
    for x in range(m):
        for o in range(3):
            B = perp_basis(alice[x][o])
            b1, b2 = B[:, 0], B[:, 1]
            Ms = [np.outer(b1, b1.conj()), np.outer(b2, b2.conj()),
                  np.outer(b1, b2.conj()) + np.outer(b2, b1.conj()),
                  1j * (np.outer(b1, b2.conj()) - np.outer(b2, b1.conj()))]
            gen[(x, o)] = np.array([herm_to_vec(M) for M in Ms]).T   # 9 x 4
    words = list(itertools.product(range(3), repeat=m))
    nw = len(words)
    nv = nw * m * 4
    rows, cols, vals = [], [], []
    for wi, w in enumerate(words):
        for x in range(m):
            Gm = gen[(x, w[x])]
            base = (wi * m + x) * 4
            for r in range(9):
                for c in range(4):
                    if abs(Gm[r, c]) > 1e-15:
                        rows.append(wi * 9 + r)
                        cols.append(base + c)
                        vals.append(Gm[r, c])
    A = sp.csr_matrix((vals, (rows, cols)), shape=(nw * 9, nv))
    y = cp.Variable((nw * m, 4))
    g = cp.Variable(9)
    Gh = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    link = [cp.real(Gh[0, 0]) == g[0], cp.real(Gh[1, 1]) == g[1], cp.real(Gh[2, 2]) == g[2],
            cp.real(Gh[0, 1]) == g[3], cp.real(Gh[0, 2]) == g[4], cp.real(Gh[1, 2]) == g[5],
            cp.imag(Gh[0, 1]) == g[6], cp.imag(Gh[0, 2]) == g[7], cp.imag(Gh[1, 2]) == g[8]]
    p, q, zr, zi = y[:, 0], y[:, 1], y[:, 2], y[:, 3]
    soc = cp.SOC(p + q, cp.vstack([p - q, 2 * zr, 2 * zi]), axis=0)
    cons = [A @ cp.vec(y.T, order='F') == cp.hstack([g] * nw), soc, g[0] + g[1] + g[2] == 1, Gh >> 0] + link
    res = {'lib': lib, 'idx': idx, 'n_words': nw}
    t0 = time.time()

    def solve(obj, name, extra=()):
        pr = cp.Problem(obj, cons + list(extra))
        try:
            pr.solve(solver=cp.CLARABEL)
        except Exception as e:  # noqa: BLE001
            res[name] = {'status': 'error ' + str(e)[:200]}
            return None
        res[name] = {'status': pr.status, 'value': None if pr.value is None else float(pr.value),
                     'g': None if g.value is None else [float(v) for v in g.value]}
        print(name, res[name], round(time.time() - t0, 1), flush=True)
        return pr

    solve(cp.Maximize(t), 'max_lambda_min', [Gh - t * np.eye(3) >> 0])
    solve(cp.Minimize(0), 'I3_feasible', [g[0] == 1 / 3, g[1] == 1 / 3, g[2] == 1 / 3, g[3] == 0, g[4] == 0, g[5] == 0,
                                          g[6] == 0, g[7] == 0, g[8] == 0])
    solve(cp.Minimize(g[0] - g[1]), 'min_G00_minus_G11')
    solve(cp.Maximize(g[0] - g[1]), 'max_G00_minus_G11')
    for k, nm in ((3, 'Re01'), (4, 'Re02'), (5, 'Re12'), (6, 'Im01'), (7, 'Im02'), (8, 'Im12')):
        solve(cp.Maximize(g[k]), 'max_' + nm)
        solve(cp.Minimize(g[k]), 'min_' + nm)
    res['time'] = round(time.time() - t0, 1)
    json.dump(res, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
