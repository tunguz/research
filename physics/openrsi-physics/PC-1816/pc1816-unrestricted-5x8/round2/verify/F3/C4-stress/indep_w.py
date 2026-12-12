#!/usr/bin/env python3
"""Independent re-implementation (verification of claim C4, track F3) of
    W = {G PSD, Tr G = 1 : every Alice word w is excludable at G}
      = {G : for every word w, G in sum_x PSD(a_{x,w_x}^perp)}
for the Fourier phase-copy family, written from scratch:
  * bases rebuilt from the orbit NAME (std basis + diag(z^e) F), steered rays
    a = conj(u); the plane a^perp is spanned by the two OTHER rays of the same
    (orthonormal) basis (no SVD);
  * support functions computed through the DUAL conic program
        h(C) = max_{G in W} Tr(CG) = min t  s.t.  t I - C - sum_w H_w >= 0,
               U_{x,w_x}^dag H_w U_{x,w_x} >= 0 (2x2, as a 4-dim SOC) for all w, x,
    (weak duality: Tr(H_w G) >= 0 for G in W, so Tr(CG) <= t); the maximiser
    G* is read off the multiplier of the 3x3 PSD constraint (real 6x6 embedding);
  * membership of a fixed G checked by a separate PRIMAL feasibility program
    (G = sum_x U Y_{w,x} U^dag, Y >= 0) whose solution is re-verified in numpy
    (residual of every word, min eigenvalue of every 2x2 block).
Label: numerical (Clarabel).
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import itertools
import json
import sys
import time
import warnings

import numpy as np
import scipy.sparse as sp

warnings.filterwarnings('ignore')

# ----------------------------------------------------------------- configs
def parse(name):
    fam, codes = name.split(':')
    N = int(fam.split('_')[0][4:])
    exps = [(int(c[0]), int(c[1]), int(c[2:])) for c in codes.split('|')]
    return N, exps


def bases(name):
    """Outcome vectors: columns of the returned unitaries."""
    N, exps = parse(name)
    z = np.exp(2j * np.pi / N)
    w = np.exp(2j * np.pi / 3)
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    out = [np.eye(3, dtype=complex)]
    for e in exps:
        out.append(np.diag([z ** x for x in e]) @ F)
    for B in out:
        assert np.allclose(B.conj().T @ B, np.eye(3), atol=1e-12)
    return out


# ------------------------------------------------- Hermitian 3x3 coordinates
def herm_basis():
    E = []
    for i in range(3):
        M = np.zeros((3, 3), complex); M[i, i] = 1; E.append(M)
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), complex); M[i, j] = 1; M[j, i] = 1; E.append(M)
        M = np.zeros((3, 3), complex); M[i, j] = 1j; M[j, i] = -1j; E.append(M)
    return E          # H = sum h_k E_k  <=>  h = (H00,H11,H22,ReH01,ImH01,ReH02,ImH02,ReH12,ImH12)


EB = herm_basis()


def h2H(h):
    return sum(h[k] * EB[k] for k in range(9))


def H2h(H):
    return np.array([H[0, 0].real, H[1, 1].real, H[2, 2].real, H[0, 1].real, H[0, 1].imag,
                     H[0, 2].real, H[0, 2].imag, H[1, 2].real, H[1, 2].imag])


def inner(C):
    """vector c with Tr(C H) = c . h for H = h2H(h)."""
    return np.array([np.trace(C @ EB[k]).real for k in range(9)])


def gellmann():
    L = []
    for (i, j) in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), complex); M[i, j] = 1; M[j, i] = 1; L.append(('sym%d%d' % (i, j), M))
        M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(('asym%d%d' % (i, j), M))
    L.append(('l3', np.diag([1, -1, 0]).astype(complex)))
    L.append(('l8', np.diag([1, 1, -2]).astype(complex) / np.sqrt(3)))
    return L


class Fam:
    def __init__(self, name):
        self.name = name
        self.B = bases(name)
        self.m = len(self.B)
        self.words = list(itertools.product(range(3), repeat=self.m))
        # steered rays a = conj(u); a^perp spanned by the conj of the other two columns
        self.U = {}
        for x, B in enumerate(self.B):
            Bc = B.conj()
            for o in range(3):
                others = [k for k in range(3) if k != o]
                U = Bc[:, others]
                a = Bc[:, o]
                assert np.allclose(a.conj() @ U, 0, atol=1e-12)
                self.U[(x, o)] = U
        # compression maps L (4x9): (p,q,r,s) of U^dag H U  ;  expansion R (9x4): h(U Y U^dag)
        self.L, self.R = {}, {}
        for key, U in self.U.items():
            Lm = np.zeros((4, 9))
            for k in range(9):
                K = U.conj().T @ EB[k] @ U
                Lm[:, k] = [K[0, 0].real, K[1, 1].real, K[0, 1].real, K[0, 1].imag]
            self.L[key] = Lm
            u1, u2 = U[:, 0], U[:, 1]
            Rm = np.stack([H2h(np.outer(u1, u1.conj())), H2h(np.outer(u2, u2.conj())),
                           H2h(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())),
                           H2h(1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj()))], axis=1)
            self.R[key] = Rm

    # ------------------------------------------------------------ dual model
    def build_dual(self, words=None):
        import cvxpy as cp
        words = self.words if words is None else words
        nw, m = len(words), self.m
        rows, cols, vals = [], [], []
        for k, w in enumerate(words):
            for x in range(m):
                Lm = self.L[(x, w[x])]
                r0 = (k * m + x) * 4
                for i in range(4):
                    for j in range(9):
                        if abs(Lm[i, j]) > 1e-15:
                            rows.append(r0 + i); cols.append(k * 9 + j); vals.append(Lm[i, j])
        A = sp.csr_matrix((vals, (rows, cols)), shape=(4 * m * nw, 9 * nw))
        h = cp.Variable(9 * nw)
        t = cp.Variable()
        cpar = cp.Parameter(9)                         # hvec-coordinates of C (C = h2H(cpar))
        z = A @ h
        Z = cp.reshape(z, (4, m * nw), order='F')      # rows p, q, r, s
        cons = [cp.SOC(Z[0, :] + Z[1, :], cp.vstack([2 * Z[2, :], 2 * Z[3, :], Z[0, :] - Z[1, :]]), axis=0)]
        S = cp.reshape(h, (9, nw), order='F') @ np.ones(nw)     # hvec of sum_w H_w
        Mv = t * H2h(np.eye(3)) - cpar - S                       # hvec of tI - C - S
        # real 6x6 embedding [[A,-B],[B,A]] of the Hermitian matrix with hvec Mv
        Ar = [[Mv[0], Mv[3], Mv[5]], [Mv[3], Mv[1], Mv[7]], [Mv[5], Mv[7], Mv[2]]]
        Bi = [[0, Mv[4], Mv[6]], [-Mv[4], 0, Mv[8]], [-Mv[6], -Mv[8], 0]]
        def e(x):
            return x if not isinstance(x, (int, float)) else cp.Constant(x)
        rowsE = []
        for i in range(3):
            rowsE.append(cp.hstack([e(Ar[i][j]) for j in range(3)] + [-e(Bi[i][j]) for j in range(3)]))
        for i in range(3):
            rowsE.append(cp.hstack([e(Bi[i][j]) for j in range(3)] + [e(Ar[i][j]) for j in range(3)]))
        Emb = cp.vstack(rowsE)
        psd = Emb >> 0
        cons.append(psd)
        prob = cp.Problem(cp.Minimize(t), cons)
        self._dual = (prob, cpar, t, psd, h, nw)

    def support(self, C):
        """h(C) = max_{G in W} Tr(CG) via the dual; returns (status, value, G*)."""
        import cvxpy as cp
        prob, cpar, t, psd, h, nw = self._dual
        cpar.value = H2h(C)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception as ex:  # noqa: BLE001
            return 'error ' + repr(ex)[:200], None, None
        if prob.status not in ('optimal', 'optimal_inaccurate'):
            return prob.status, None, None
        Y = np.asarray(psd.dual_value)
        P = Y[:3, :3] + Y[3:, 3:]
        Q = Y[3:, :3] - Y[:3, 3:]
        G = P + 1j * Q
        G = (G + G.conj().T) / 2
        return prob.status, float(t.value), G

    # --------------------------------------------------------- primal check
    def member(self, G, words=None):
        """Primal feasibility of G in W; returns dict with numpy-verified residuals."""
        import cvxpy as cp
        words = self.words if words is None else words
        nw, m = len(words), self.m
        rows, cols, vals = [], [], []
        for k, w in enumerate(words):
            for x in range(m):
                Rm = self.R[(x, w[x])]
                c0 = (k * m + x) * 4
                for i in range(9):
                    for j in range(4):
                        if abs(Rm[i, j]) > 1e-15:
                            rows.append(k * 9 + i); cols.append(c0 + j); vals.append(Rm[i, j])
        A = sp.csr_matrix((vals, (rows, cols)), shape=(9 * nw, 4 * m * nw))
        y = cp.Variable(4 * m * nw)
        Yr = cp.reshape(y, (4, m * nw), order='F')
        g = H2h(G)
        rhs = np.tile(g, nw)
        cons = [A @ y == rhs,
                cp.SOC(Yr[0, :] + Yr[1, :], cp.vstack([2 * Yr[2, :], 2 * Yr[3, :], Yr[0, :] - Yr[1, :]]), axis=0)]
        prob = cp.Problem(cp.Minimize(0), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception as ex:  # noqa: BLE001
            return {'status': 'error ' + repr(ex)[:200]}
        out = {'status': prob.status}
        if y.value is None:
            return out
        yv = np.asarray(y.value).reshape(m * nw, 4)
        # numpy verification
        maxres = 0.0
        mineig = np.inf
        for k, w in enumerate(words):
            acc = np.zeros((3, 3), complex)
            for x in range(m):
                p, q, r, s = yv[k * m + x]
                Y = np.array([[p, r + 1j * s], [r - 1j * s, q]])
                mineig = min(mineig, np.linalg.eigvalsh(Y)[0])
                U = self.U[(x, w[x])]
                acc += U @ Y @ U.conj().T
            maxres = max(maxres, np.abs(acc - G).max())
        out['max_residual'] = float(maxres)
        out['min_block_eig'] = float(mineig)
        return out


def gstats(G):
    ev = np.sort(np.linalg.eigvalsh((G + G.conj().T) / 2))
    return {'eig': [float(v) for v in ev], 'trace': float(np.trace(G).real),
            'purity': float(np.trace(G @ G).real),
            'G': [[[float(z.real), float(z.imag)] for z in row] for row in G]}


def run_support(name, outdir):
    t0 = time.time()
    F = Fam(name)
    F.build_dual()
    rec = {'name': name, 'm': F.m, 'words': len(F.words), 'support': {}, 'points': {}}
    for lab, Lm in gellmann():
        for sg in (1, -1):
            st, v, G = F.support(sg * Lm)
            key = '%s%+d' % (lab, sg)
            rec['support'][key] = v
            rec['points'][key] = None if G is None else gstats(G)
            rec.setdefault('status', {})[key] = st
    vals = [abs(v) for v in rec['support'].values() if v is not None]
    rec['max_abs_support'] = max(vals) if vals else None
    rec['n_none'] = sum(v is None for v in rec['support'].values())
    rec['time'] = round(time.time() - t0, 2)
    fn = os.path.join(outdir, 'sup_' + name.replace(':', '_').replace('|', '-') + '.json')
    json.dump(rec, open(fn, 'w'), indent=1)
    print(name, 'm', F.m, 'max|h| %.3g' % rec['max_abs_support'], 'none', rec['n_none'], '%.1fs' % rec['time'], flush=True)
    return rec


if __name__ == '__main__':
    mode = sys.argv[1]
    outdir = os.path.dirname(os.path.abspath(__file__))
    if mode == 'support':
        for nm in sys.argv[2:]:
            run_support(nm, os.path.join(outdir, 'data'))
