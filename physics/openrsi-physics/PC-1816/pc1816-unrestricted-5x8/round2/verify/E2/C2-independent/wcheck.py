#!/usr/bin/env python3
"""NUMERICAL side check of the W-flag breakdown quoted in claim C2.

W = {G PSD, tr G = 1 : G in K_w for all 3^7 words w}, K_w = sum_{a in w} PSD(a-perp).
Own formulation, solved directly with Clarabel as an SOCP: each block
PSD(a-perp) is B X B^dag with B an orthonormal 3x2 basis of a-perp and X a
2x2 Hermitian PSD matrix [[p, r + i s], [r - i s, q]] <=> (p+q, p-q, 2r, 2s) in SOC(4).
Support function h(D) = max tr(D G) over W for the 16 directions +-D_k,
D_k = Gell-Mann_k / sqrt(2) (Frobenius normalised).  Reports max_k h, i.e.
the extent of W beyond I/3 (tr D = 0).
Usage: wcheck.py out.jsonl idx1 idx2 ...   (idx as comma-separated bases)"""
import itertools
import json
import os
import sys

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np                    # noqa: E402
import scipy.sparse as sp             # noqa: E402
import clarabel                       # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_c2 import build_e57, to_c  # noqa: E402


def gellmann():
    L = []
    for i, j in itertools.combinations(range(3), 2):
        M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
        M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return [M / np.sqrt(2) for M in L]


# real parametrisation of a Hermitian 3x3 G: g = (G00, G11, G22, Re G01, Im G01, Re G02, Im G02, Re G12, Im G12)
OFF = [(0, 1), (0, 2), (1, 2)]


def herm_to_g(M):
    g = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    for i, j in OFF:
        g += [M[i, j].real, M[i, j].imag]
    return np.array(g)


def block_map(B):
    """9x4 real matrix: (p, q, r, s) -> g of B X B^dag."""
    cols = []
    E = [np.array([[1, 0], [0, 0]], complex), np.array([[0, 0], [0, 1]], complex),
         np.array([[0, 1], [1, 0]], complex), np.array([[0, 1j], [-1j, 0]], complex)]
    for X in E:
        cols.append(herm_to_g(B @ X @ B.conj().T))
    return np.array(cols).T


def perp(a):
    a = a / np.linalg.norm(a)
    _, _, vh = np.linalg.svd(a.conj().reshape(1, 3))
    return vh[1:].conj().T


def solve_W(idx, rays, bases, dirs):
    R = [[np.array([to_c(t) for t in rays[i]]) for i in bases[b]] for b in idx]
    BM = [[block_map(perp(a)) for a in Rb] for Rb in R]
    words = list(itertools.product(range(3), repeat=7))
    nb = 7 * len(words)
    nv = 9 + 4 * nb
    rows, cols, vals = [], [], []
    r0 = 0
    for wi, w in enumerate(words):
        for c in range(9):
            rows.append(r0 + c); cols.append(c); vals.append(1.0)
        for x, o in enumerate(w):
            M = BM[x][o]
            base = 9 + 4 * (wi * 7 + x)
            for c in range(9):
                for k in range(4):
                    if M[c, k] != 0:
                        rows.append(r0 + c); cols.append(base + k); vals.append(-M[c, k])
        r0 += 9
    # trace row
    for c in range(3):
        rows.append(r0); cols.append(c); vals.append(1.0)
    r0 += 1
    neq = r0
    b = np.zeros(neq); b[-1] = 1.0
    # SOC rows: s = (p+q, p-q, 2r, 2s) = -A x  (b = 0)
    srows, scols, svals = [], [], []
    T = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], float)
    for kb in range(nb):
        base = 9 + 4 * kb
        for i in range(4):
            for j in range(4):
                if T[i, j] != 0:
                    srows.append(4 * kb + i); scols.append(base + j); svals.append(-T[i, j])
    A = sp.vstack([sp.csc_matrix((vals, (rows, cols)), shape=(neq, nv)),
                   sp.csc_matrix((svals, (srows, scols)), shape=(4 * nb, nv))]).tocsc()
    bb = np.concatenate([b, np.zeros(4 * nb)])
    cones = [clarabel.ZeroConeT(neq)] + [clarabel.SecondOrderConeT(4)] * nb
    P = sp.csc_matrix((nv, nv))
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    out = []
    for D in dirs:
        d = herm_to_g(D) * np.array([1, 1, 1, 2, 2, 2, 2, 2, 2])   # tr(D G) = d . g
        q = np.zeros(nv); q[:9] = -d
        sol = clarabel.DefaultSolver(P, q, A, bb, cones, st).solve()
        out.append((str(sol.status), -sol.obj_val if sol.x is not None else None))
    return out


def main():
    outp = sys.argv[1]
    rays, bases = build_e57()
    dirs = []
    for D in gellmann():
        dirs += [D, -D]
    done = set()
    if os.path.exists(outp):
        for l in open(outp):
            done.add(tuple(json.loads(l)['idx']))
    for s in sys.argv[2:]:
        idx = [int(t) for t in s.split(',')]
        if tuple(idx) in done:
            continue
        res = solve_W(idx, rays, bases, dirs)
        vals = [v for _, v in res if v is not None]
        rec = {'idx': idx, 'statuses': sorted(set(st for st, _ in res)), 'h': [v for _, v in res],
               'max_extent': max(vals) if vals else None}
        with open(outp, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(json.dumps({'idx': idx, 'statuses': rec['statuses'], 'max_extent': rec['max_extent']}), flush=True)


if __name__ == '__main__':
    main()
