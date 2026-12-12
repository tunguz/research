#!/usr/bin/env python3
"""Independent W model: W = {G : tr G = 1, G in sum_x PSD(a_{x,w_x}^perp) for every word w}.
2x2 blocks via real 4x4 PSD embedding (Clarabel PSDTriangleConeT(4)).  NUMERICAL."""
import numpy as np, scipy.sparse as sp, clarabel
from mylib import Cfg, SVEC4, SVEC6, hv, hm, DW


def gellmann():
    L = []
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
        M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


class WModel:
    def __init__(self, cfg, words=None, with_t=False):
        self.cfg = cfg
        words = list(range(cfg.nb)) if words is None else list(words)
        self.words = words
        m = cfg.m
        nW = len(words)
        self.with_t = with_t
        # variable layout: G (9) | t (1 if with_t) | Q blocks (4 each)
        off = 9 + (1 if with_t else 0)
        self.nv = off + 4 * m * nW
        rows_eq = []
        # equality per word: sum_x M_x q_x - G = 0
        Ar, Ac, Av = [], [], []
        r0 = 0
        for k, w in enumerate(words):
            for x in range(m):
                Mx = cfg.gR[cfg.wrays[w][x]]
                col0 = off + 4 * (k * m + x)
                for i in range(9):
                    for jj in range(4):
                        if Mx[i, jj] != 0:
                            Ar.append(r0 + i); Ac.append(col0 + jj); Av.append(Mx[i, jj])
            for i in range(9):
                Ar.append(r0 + i); Ac.append(i); Av.append(-1.0)
            r0 += 9
        # trace = 1
        for i in range(3):
            Ar.append(r0); Ac.append(i); Av.append(1.0)
        b = [0.0] * r0 + [1.0]
        r0 += 1
        neq = r0
        cones = [clarabel.ZeroConeT(neq)]
        # PSD blocks: s = -(-SVEC4 q) -> rows with A = -SVEC4
        for k in range(nW * m):
            col0 = off + 4 * k
            for i in range(10):
                for jj in range(4):
                    if SVEC4[i, jj] != 0:
                        Ar.append(r0 + i); Ac.append(col0 + jj); Av.append(-SVEC4[i, jj])
            b += [0.0] * 10
            r0 += 10
            cones.append(clarabel.PSDTriangleConeT(4))
        if with_t:
            # G - t I PSD (6x6 embedding): s = SVEC6 hv(G) - t SVEC6 hv(I)
            sI = SVEC6 @ hv(np.eye(3))
            for i in range(21):
                for jj in range(9):
                    if SVEC6[i, jj] != 0:
                        Ar.append(r0 + i); Ac.append(jj); Av.append(-SVEC6[i, jj])
                Ar.append(r0 + i); Ac.append(9); Av.append(sI[i])
            b += [0.0] * 21
            r0 += 21
            cones.append(clarabel.PSDTriangleConeT(6))
        self.A = sp.csc_matrix((Av, (Ar, Ac)), shape=(r0, self.nv))
        self.b = np.array(b)
        self.cones = cones

    def solve(self, qG=None, qt=None):
        q = np.zeros(self.nv)
        if qG is not None:
            q[:9] = qG
        if qt is not None:
            q[9] = qt
        st = clarabel.DefaultSettings(); st.verbose = False
        st.max_iter = 300
        sol = clarabel.DefaultSolver(sp.csc_matrix((self.nv, self.nv)), q, self.A, self.b, self.cones, st).solve()
        return sol

    def support(self, D):
        """max tr(D G) over W (D Hermitian)."""
        qG = -(DW * hv(D))
        sol = self.solve(qG=qG)
        s = str(sol.status)
        if 'Infeasible' in s:
            return s, None, None
        G = hm(np.array(sol.x[:9]))
        return s, float(np.real(np.trace(D @ G))), G

    def max_lmin(self):
        sol = self.solve(qt=-1.0)
        s = str(sol.status)
        if 'Infeasible' in s:
            return s, None, None
        return s, float(sol.x[9]), hm(np.array(sol.x[:9]))
