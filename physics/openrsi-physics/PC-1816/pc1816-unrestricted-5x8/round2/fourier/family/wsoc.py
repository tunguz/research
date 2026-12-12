#!/usr/bin/env python3
"""Fast SOCP formulation of the admissible-marginal set
    W = {G PSD, Tr G = 1 : every Alice word w is excludable at G}
      = {G : for every word w, G = sum_x X_{w,x}, X_{w,x} PSD on a_{x,w_x}^perp}.
A 2x2 Hermitian PSD block [[p, z], [z*, q]] is the second-order cone
||(2 Re z, 2 Im z, p - q)|| <= p + q, so W is cut out by one 3x3 PSD block
(G) and 3^m * m four-dimensional second-order cones.  Same model as
attack/povm/families/wset.py (which uses cvxpy 2x2 Hermitian variables).
Label: numerical (Clarabel).
"""
import os
import sys
import warnings

import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
warnings.filterwarnings('ignore')

# real coordinates of a 3x3 Hermitian matrix
IDX = [(0, 0, 'r'), (1, 1, 'r'), (2, 2, 'r'), (0, 1, 'r'), (0, 1, 'i'), (0, 2, 'r'), (0, 2, 'i'), (1, 2, 'r'), (1, 2, 'i')]


def hvec(M):
    return np.array([M[i, j].real if t == 'r' else M[i, j].imag for i, j, t in IDX])


def plane_basis(a):
    a = np.asarray(a, dtype=complex)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def ray_block(a):
    """9x4 real matrix: hvec(U Y U^dag) = R @ (p, q, r, s), Y = [[p, r+is], [r-is, q]]."""
    U = plane_basis(a)
    u1, u2 = U[:, 0], U[:, 1]
    Mp = np.outer(u1, u1.conj())
    Mq = np.outer(u2, u2.conj())
    Mr = np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())
    Ms = 1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj())
    return np.stack([hvec(Mp), hvec(Mq), hvec(Mr), hvec(Ms)], axis=1)


class WModel:
    """cvxpy model of W for a Config C (optionally restricted to a list of words
    and/or to diagonal G)."""

    def __init__(self, C, words=None, diagonal=False):
        import cvxpy as cp
        self.C = C
        words = C.words if words is None else words
        self.words = words
        m = C.m
        blocks = {C.slot[s]: ray_block(a) for s, a in enumerate(C.rays)}
        nw = len(words)
        rows, cols, vals = [], [], []
        for k, w in enumerate(words):
            for x, o in enumerate(w):
                R = blocks[(x, o)]
                base_c = (k * m + x) * 4
                for i in range(9):
                    for j in range(4):
                        if abs(R[i, j]) > 1e-15:
                            rows.append(k * 9 + i)
                            cols.append(base_c + j)
                            vals.append(R[i, j])
        A = sp.csr_matrix((vals, (rows, cols)), shape=(9 * nw, 4 * m * nw))
        self.y = cp.Variable(4 * m * nw)
        Y = cp.reshape(self.y, (4, m * nw), order='F')     # columns (p, q, r, s)
        Gv = cp.Variable((3, 3), hermitian=True)
        self.Gvar = Gv
        self.g = cp.hstack([cp.real(Gv[0, 0]), cp.real(Gv[1, 1]), cp.real(Gv[2, 2]),
                            cp.real(Gv[0, 1]), cp.imag(Gv[0, 1]), cp.real(Gv[0, 2]), cp.imag(Gv[0, 2]),
                            cp.real(Gv[1, 2]), cp.imag(Gv[1, 2])])
        self.cons = [Gv >> 0, cp.real(cp.trace(Gv)) == 1]
        if diagonal:
            self.cons += [self.g[3:] == 0]
        Rep = sp.kron(np.ones((nw, 1)), sp.identity(9)).tocsr()
        self.cons += [A @ self.y == Rep @ self.g]
        t = Y[0, :] + Y[1, :]
        X = cp.vstack([2 * Y[2, :], 2 * Y[3, :], Y[0, :] - Y[1, :]])
        self.cons += [cp.SOC(t, X, axis=0)]

    def solve(self, obj_vec, sense='max', extra=None):
        """Optimise obj_vec . g (g = hvec(G)).  Returns (status, value, G)."""
        import cvxpy as cp
        e = obj_vec @ self.g
        prob = cp.Problem(cp.Maximize(e) if sense == 'max' else cp.Minimize(e), self.cons + (extra or []))
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception as ex:  # noqa: BLE001
            return 'error ' + repr(ex)[:200], None, None
        if prob.status not in ('optimal', 'optimal_inaccurate'):
            return prob.status, None, None
        return prob.status, float(prob.value), np.asarray(self.Gvar.value)


def g_to_G(g):
    G = np.zeros((3, 3), dtype=complex)
    G[0, 0], G[1, 1], G[2, 2] = g[0], g[1], g[2]
    G[0, 1] = g[3] + 1j * g[4]
    G[0, 2] = g[5] + 1j * g[6]
    G[1, 2] = g[7] + 1j * g[8]
    G[1, 0], G[2, 0], G[2, 1] = np.conj(G[0, 1]), np.conj(G[0, 2]), np.conj(G[1, 2])
    return G


def gellmann_dirs():
    """hvec-coefficient vectors c with c . g = Tr(lambda_k G) for the 8 Gell-Mann matrices."""
    out = []
    # off-diagonal real/imag parts: Tr(lambda G) = 2 Re G_ij or 2 Im G_ij (sign conventions irrelevant: both signs used)
    for k in (3, 4, 5, 6, 7, 8):
        c = np.zeros(9)
        c[k] = 2.0
        out.append(('offdiag_%d' % k, c))
    out.append(('l3', np.array([1, -1, 0, 0, 0, 0, 0, 0, 0], dtype=float)))
    out.append(('l8', np.array([1, 1, -2, 0, 0, 0, 0, 0, 0], dtype=float) / np.sqrt(3)))
    return out
