#!/usr/bin/env python3
"""Independent re-implementation (verifier C4-stress) of the objects used by
track E2's wset7.py:
  * the E57 ray library (entries in {0} u 6th roots of unity) and its bases,
    rebuilt here and compared with library_sweep's ordering (imported read-only
    only to map basis indices);
  * a PRIMAL distance oracle for G in K_w = sum_r PSD(r^perp):
        dist_w(G) = min_{Q_r >= 0} || G - sum_r U_r Q_r U_r^dag ||_inf
    (inf-norm over the 9 real coordinates of a Hermitian 3x3), solved with
    Clarabel or SCS called directly.  dist_w(G) = 0 iff G in K_w.  This is a
    different formulation (primal, l_inf residual) from E2's dual box-normalised
    value.
  * a full-word relaxation-free W SDP: max tr(D G) s.t. tr G = 1 and G in K_w
    for ALL words w (deduplicated, minimal ray sets only).
Numerical."""
import itertools
import os
import sys

import numpy as np
from scipy import sparse

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


def e57_rays():
    vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, complex)
        n = np.linalg.norm(v)
        if n < 1e-9:
            continue
        v = v / n
        if not any(abs(abs(np.vdot(r, v)) - 1) < 1e-9 for r in rays):
            rays.append(v)
    return rays


def e57_bases(rays):
    n = len(rays)
    out = []
    for i, j, k in itertools.combinations(range(n), 3):
        if (abs(np.vdot(rays[i], rays[j])) < 1e-9 and abs(np.vdot(rays[i], rays[k])) < 1e-9
                and abs(np.vdot(rays[j], rays[k])) < 1e-9):
            out.append((i, j, k))
    return out


def load_library():
    """Own construction; cross-checked against library_sweep (ordering)."""
    rays = e57_rays()
    bases = e57_bases(rays)
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    LS.init('e57')
    assert len(LS.RAYS) == len(rays), (len(LS.RAYS), len(rays))
    for a, b in zip(LS.RAYS, rays):
        assert abs(abs(np.vdot(a, b)) - 1) < 1e-9
    assert [tuple(b) for b in LS.BASES] == bases
    return rays, bases


def coords(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def from_coords(g):
    G = np.zeros((3, 3), complex)
    G[0, 0], G[1, 1], G[2, 2] = g[0], g[1], g[2]
    G[0, 1] = g[3] + 1j * g[4]; G[1, 0] = np.conj(G[0, 1])
    G[0, 2] = g[5] + 1j * g[6]; G[2, 0] = np.conj(G[0, 2])
    G[1, 2] = g[7] + 1j * g[8]; G[2, 1] = np.conj(G[1, 2])
    return G


def plane_U(r):
    P = np.eye(3) - np.outer(r, r.conj())
    w, V = np.linalg.eigh(P)
    U = V[:, w > 0.5]
    assert U.shape == (3, 2)
    return U


def plane_M(U):
    """9x4 map (p, q, Re z, Im z) -> coords(U [[p, z], [z*, q]] U^dag)."""
    B = [np.array([[1, 0], [0, 0]], complex), np.array([[0, 0], [0, 1]], complex),
         np.array([[0, 1], [1, 0]], complex), np.array([[0, 1j], [-1j, 0]], complex)]
    return np.array([coords(U @ b @ U.conj().T) for b in B]).T


SOC_Q = -np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], float)


class Oracle:
    def __init__(self, rays, solver='clarabel'):
        self.M = [plane_M(plane_U(r)) for r in rays]
        self.solver = solver

    def dist(self, rayset, g):
        """min s s.t. |g - sum_r M_r q_r|_inf <= s, Q_r >= 0.  Returns (s, status)."""
        rs = sorted(set(rayset))
        k = len(rs)
        nv = 1 + 4 * k
        Mbig = np.zeros((9, nv))
        for i, r in enumerate(rs):
            Mbig[:, 1 + 4 * i:5 + 4 * i] = self.M[r]
        A1 = Mbig.copy(); A1[:, 0] = -1          # (Mq)_j - s <= g_j
        A2 = -Mbig.copy(); A2[:, 0] = -1         # -(Mq)_j - s <= -g_j
        rows = [A1, A2]
        b = [g, -g]
        for i in range(k):
            S = np.zeros((4, nv)); S[:, 1 + 4 * i:5 + 4 * i] = SOC_Q
            rows.append(S); b.append(np.zeros(4))
        A = np.vstack(rows)
        bb = np.concatenate(b)
        c = np.zeros(nv); c[0] = 1
        if self.solver == 'clarabel':
            import clarabel
            st = clarabel.DefaultSettings(); st.verbose = False
            st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
            st.max_iter = 400
            cones = [clarabel.NonnegativeConeT(18)] + [clarabel.SecondOrderConeT(4)] * k
            sol = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), c, sparse.csc_matrix(A), bb, cones, st).solve()
            x = np.array(sol.x)
            status = str(sol.status)
        else:
            import scs
            data = dict(A=sparse.csc_matrix(A), b=bb, c=c)
            cone = dict(l=18, q=[4] * k)
            solver = scs.SCS(data, cone, verbose=False, eps_abs=1e-11, eps_rel=1e-11, max_iters=200000)
            out = solver.solve()
            x = out['x']
            status = out['info']['status']
        # recompute the residual from the returned Q's after projecting each Q_r to PSD
        # (so the reported number is an honest upper bound on the distance)
        res = g.copy()
        for i, r in enumerate(rs):
            p, q, a, bq = x[1 + 4 * i:5 + 4 * i]
            Q = np.array([[p, a + 1j * bq], [a - 1j * bq, q]])
            w, V = np.linalg.eigh(Q)
            Q = (V * np.maximum(w, 0)) @ V.conj().T
            qv = np.array([Q[0, 0].real, Q[1, 1].real, Q[0, 1].real, Q[0, 1].imag])
            res = res - self.M[r] @ qv
        return float(np.max(np.abs(res))), float(x[0]), status


def word_raysets(bases, rays_idx_bases, idx):
    """bases: list of ray-index triples; idx: Alice basis indices."""
    return [[bases[b][o] for b in idx] for o in []]


def max_violation(oracle, B7, g, prune=1e-9):
    """DFS over words with prefix pruning (K_prefix subset K_word, so
    dist_word <= dist_prefix).  Returns worst (upper-bound) leaf distance among
    non-pruned leaves, counts, and the worst words."""
    cache = {}
    leaves = []

    def d(rs):
        key = frozenset(rs)
        if key not in cache:
            cache[key] = oracle.dist(key, g)
        return cache[key]

    m = len(B7)

    def rec(x, rs, word):
        if x > 0:
            ub, s, st = d(rs)
            if ub <= prune:
                return
            if x == m:
                leaves.append((ub, s, st, tuple(word)))
                return
        for o in range(3):
            rec(x + 1, rs + [B7[x][o]], word + [o])
    rec(0, [], [])
    leaves.sort(reverse=True)
    return leaves, len(cache)


def gellmann():
    D = []
    D.append(np.diag([1, -1, 0]).astype(complex) / np.sqrt(2))
    D.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(6))
    for (k, l) in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), complex); M[k, l] = M[l, k] = 1 / np.sqrt(2); D.append(M)
        M = np.zeros((3, 3), complex); M[k, l] = 1j / np.sqrt(2); M[l, k] = -1j / np.sqrt(2); D.append(M)
    return D


def minimal_raysets(B7):
    sets = set()
    for w in itertools.product(range(3), repeat=len(B7)):
        sets.add(frozenset(B7[x][o] for x, o in enumerate(w)))
    sets = sorted(sets, key=len)
    minimal = []
    for s in sets:
        if not any(t <= s for t in minimal):
            minimal.append(s)
    return minimal


def full_W_max(oracle, raysets, D, solver='clarabel'):
    """max tr(D G) s.t. tr G = 1, G = sum_r M_r q_{w,r} (Q >= 0) for every rayset."""
    nG = 9
    nv = nG + sum(4 * len(s) for s in raysets)
    eq_rows, eq_cols, eq_vals = [], [], []
    soc_rows, soc_cols, soc_vals = [], [], []
    row = 0
    off = nG
    srow = 0
    for s in raysets:
        for j in range(9):
            eq_rows.append(row + j); eq_cols.append(j); eq_vals.append(-1.0)
        for r in sorted(s):
            M = oracle.M[r]
            for j in range(9):
                for t in range(4):
                    if abs(M[j, t]) > 1e-15:
                        eq_rows.append(row + j); eq_cols.append(off + t); eq_vals.append(M[j, t])
            for a in range(4):
                for t in range(4):
                    if SOC_Q[a, t] != 0:
                        soc_rows.append(srow + a); soc_cols.append(off + t); soc_vals.append(SOC_Q[a, t])
            srow += 4
            off += 4
        row += 9
    # trace row
    for j in range(3):
        eq_rows.append(row); eq_cols.append(j); eq_vals.append(1.0)
    neq = row + 1
    Aeq = sparse.csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(neq, nv))
    Asoc = sparse.csc_matrix((soc_vals, (soc_rows, soc_cols)), shape=(srow, nv))
    A = sparse.vstack([Aeq, Asoc]).tocsc()
    b = np.zeros(neq + srow); b[neq - 1] = 1.0
    c = np.zeros(nv)
    c[:9] = -coords_dual(D)
    if solver == 'clarabel':
        import clarabel
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        cones = [clarabel.ZeroConeT(neq)] + [clarabel.SecondOrderConeT(4)] * (srow // 4)
        sol = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), c, A, b, cones, st).solve()
        x = np.array(sol.x); status = str(sol.status)
    else:
        import scs
        solver_ = scs.SCS(dict(A=A, b=b, c=c), dict(z=neq, q=[4] * (srow // 4)), verbose=False,
                          eps_abs=1e-9, eps_rel=1e-9, max_iters=20000)
        out = solver_.solve(); x = out['x']; status = out['info']['status']
    G = from_coords(x[:9])
    return float(np.real(np.trace(D @ G))), G, status


def coords_dual(D):
    """vector c with c . coords(G) = tr(D G) for Hermitian D, G."""
    E = []
    for j in range(9):
        g = np.zeros(9); g[j] = 1
        E.append(np.real(np.trace(D @ from_coords(g))))
    return np.array(E)
