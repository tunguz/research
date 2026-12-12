#!/usr/bin/env python3
"""Fast conic tools for the any-state analysis (track N, round two).

Model (steered convention, see ROOT/search/povm_check.py): Alice rays a,
a word w = one ray per Alice setting, K(w) = sum_x PSD(a_{x,w_x}^perp).
W = {G >= 0, tr G = 1 : G in K(w) for every word w}.

All problems are solved with Clarabel directly (no CVXPY): a 2x2 Hermitian
PSD block [[p, z], [z*, s]] is the second-order cone p + s >= |(p - s, 2 Re z,
2 Im z)|, so W is the feasible set of an SOCP.  Hermitian 3x3 matrices are
stored as 9 reals  [G00, G11, G22, Re G01, Im G01, Re G02, Im G02, Re G12,
Im G12];  tr(H M) = vec(H) . (DW * vec(M)),  DW = (1,1,1,2,2,2,2,2,2).
Everything here is NUMERICAL (floating point).
"""
import itertools
import os
import sys
import warnings

import numpy as np
import scipy.sparse as sp

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
warnings.filterwarnings('ignore')

import clarabel  # noqa: E402

DW = np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], dtype=float)
PAIRS = [(0, 1), (0, 2), (1, 2)]

_LIB = {}


def library(lib):
    """(RAYS, BASES) of a library of search/library_sweep.py (cached)."""
    if lib not in _LIB:
        import library_sweep as LS
        rays = LS.library(lib)
        _LIB[lib] = (rays, LS.bases_of(rays))
    return _LIB[lib]


def alice_from(lib, idx):
    rays, bases = library(lib)
    return [[rays[i] for i in bases[b]] for b in idx]


def hvec(M):
    M = np.asarray(M)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def hmat(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(PAIRS):
        M[i, j] = v[3 + 2 * k] + 1j * v[4 + 2 * k]
        M[j, i] = np.conj(M[i, j])
    return M


def plane_basis(a):
    """Orthonormal 3x2 basis of a^perp (complex)."""
    _, _, vh = np.linalg.svd(np.asarray(a, dtype=complex).conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def block_matrix(U):
    """9x4 real matrix B with vec(U Y U^dag) = B @ (t, x1, x2, x3), where
    Y = [[(t+x1)/2, (x2+i x3)/2], [(x2-i x3)/2, (t-x1)/2]]  (Y >= 0 iff SOC)."""
    u1, u2 = U[:, 0], U[:, 1]
    o11 = np.outer(u1, u1.conj())
    o22 = np.outer(u2, u2.conj())
    o12 = np.outer(u1, u2.conj())
    o21 = np.outer(u2, u1.conj())
    cols = [(o11 + o22) / 2, (o11 - o22) / 2, (o12 + o21) / 2, (1j * o12 - 1j * o21) / 2]
    return np.array([hvec(c) for c in cols]).T


def line_vec(v):
    v = np.asarray(v, dtype=complex)
    return hvec(np.outer(v, v.conj()))


class Geo:
    """Alice configuration with per-slot plane blocks."""

    def __init__(self, alice):
        from evaluator import Config
        self.C = Config(alice)
        C = self.C
        self.m = C.m
        self.words = C.words
        self.nw = len(C.words)
        self.B = {}
        self.U = {}
        for s, a in enumerate(C.rays):
            U = plane_basis(a)
            self.U[C.slot[s]] = U
            self.B[C.slot[s]] = block_matrix(U)


SOLVED = ('Solved', 'AlmostSolved')


def _settings(**kw):
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.max_iter = kw.get('max_iter', 200)
    st.tol_gap_abs = kw.get('tol', 1e-9)
    st.tol_gap_rel = kw.get('tol', 1e-9)
    st.tol_feas = kw.get('tol', 1e-9)
    st.tol_infeas_abs = 1e-9
    st.tol_infeas_rel = 1e-9
    return st


def svec_psd_rows(nvar, gidx, tidx):
    """Rows (as a dense array of shape (21, nvar)) mapping x -> svec(R) where
    R = [[Re X, -Im X], [Im X, Re X]] (6x6) and X = G - t I (Hermitian 3x3);
    Clarabel's PSDTriangleConeT convention: upper triangle, column-major,
    off-diagonals scaled by sqrt(2)."""
    # coefficient of each entry of X in terms of the 9 g-variables and t
    # Xr[a][b], Xi[a][b] as dicts var -> coef
    def xr(a, b):
        if a == b:
            d = {gidx + a: 1.0}
            if tidx is not None:
                d[tidx] = -1.0
            return d
        i, j = min(a, b), max(a, b)
        k = PAIRS.index((i, j))
        return {gidx + 3 + 2 * k: 1.0}

    def xi(a, b):
        if a == b:
            return {}
        i, j = min(a, b), max(a, b)
        k = PAIRS.index((i, j))
        sgn = 1.0 if a < b else -1.0
        return {gidx + 4 + 2 * k: sgn}

    def R(r, c):
        if r < 3 and c < 3:
            return xr(r, c)
        if r < 3 and c >= 3:
            return {k: -v for k, v in xi(r, c - 3).items()}
        if r >= 3 and c < 3:
            return xi(r - 3, c)
        return xr(r - 3, c - 3)

    rows = []
    for c in range(6):
        for r in range(c + 1):
            d = R(r, c)
            sc = 1.0 if r == c else np.sqrt(2.0)
            row = np.zeros(nvar)
            for k, v in d.items():
                row[k] += sc * v
            rows.append(row)
    return np.array(rows)


def solve_W(geo, words=None, objective='feas', D=None, lmin=False, cond_ratio=None, tol=1e-9,
            fixed_G=None, max_iter=200, solver='clarabel'):
    """SOCP over the W-relaxation restricted to `words` (indices into geo.words;
    default all).  objective: 'feas' (0), 'lmin' (maximize lambda_min(G)),
    'support' (maximize tr(D G)).  cond_ratio c adds  t I <= G <= c t I
    (Schmidt condition (ii) with c = 4 m^2).  Returns dict with status, G, t,
    value, and per-word dual vectors (for certificates)."""
    widx = list(range(geo.nw)) if words is None else list(words)
    m = geo.m
    nwd = len(widx)
    use_t = (objective == 'lmin') or lmin or (cond_ratio is not None)
    ng = 9
    tid = ng if use_t else None
    off = ng + (1 if use_t else 0)
    nvar = off + 4 * m * nwd
    rows, cols, vals = [], [], []
    b = []
    r = 0
    # tr G = 1
    for k in range(3):
        rows.append(r); cols.append(k); vals.append(1.0)
    b.append(1.0)
    r += 1
    nzero = 1
    # word equalities: sum_x B y - g = 0
    word_row0 = r
    for qi, wi in enumerate(widx):
        w = geo.words[wi]
        for x in range(m):
            Bm = geo.B[(x, w[x])]
            c0 = off + 4 * (qi * m + x)
            for i in range(9):
                for j in range(4):
                    if Bm[i, j] != 0.0:
                        rows.append(r + i); cols.append(c0 + j); vals.append(Bm[i, j])
        for i in range(9):
            rows.append(r + i); cols.append(i); vals.append(-1.0)
            b.append(0.0)
        r += 9
        nzero += 9
    cones = [clarabel.ZeroConeT(nzero)]
    # SOC blocks: -y + s = 0
    for qi in range(nwd):
        for x in range(m):
            c0 = off + 4 * (qi * m + x)
            for j in range(4):
                rows.append(r + j); cols.append(c0 + j); vals.append(-1.0)
                b.append(0.0)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
    dense_extra = []
    if use_t:
        Rr = svec_psd_rows(nvar, 0, tid)
        dense_extra.append((Rr, 'psd'))
        if cond_ratio is not None:
            # c t I - G >= 0  ->  rows of svec of (c t I - G) = -svec(G - c t I)
            # build via X = G - (c t) I and negate
            R2 = svec_psd_rows(nvar, 0, None)
            # add +c t on diagonal of X' = c t I - G  => X' = -(G) + c t I
            R2 = -R2
            # diagonal positions in svec: indices of (r==c)
            pos = 0
            diag_pos = []
            for c in range(6):
                for rr in range(c + 1):
                    if rr == c:
                        diag_pos.append(pos)
                    pos += 1
            for p in diag_pos:
                R2[p, tid] += cond_ratio
            dense_extra.append((R2, 'psd'))
        # t >= 0
    for Rr, kind in dense_extra:
        nr = Rr.shape[0]
        ii, jj = np.nonzero(Rr)
        for i, j in zip(ii, jj):
            rows.append(r + i); cols.append(j); vals.append(-Rr[i, j])
        b.extend([0.0] * nr)
        r += nr
        cones.append(clarabel.PSDTriangleConeT(6))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    bvec = np.array(b)
    q = np.zeros(nvar)
    if objective == 'lmin':
        q[tid] = -1.0
    elif objective == 'support':
        q[:9] = -(DW * hvec(D))
    if solver == 'scs':
        return _solve_scs(A, bvec, q, cones, nzero, nwd, m, use_t, word_row0, widx)
    P = sp.csc_matrix((nvar, nvar))
    st = _settings(tol=tol, max_iter=max_iter)
    solver = clarabel.DefaultSolver(P, q, A, bvec, cones, st)
    sol = solver.solve()
    status = str(sol.status).split('.')[-1]
    out = {'status': status, 'iters': sol.iterations}
    if status in SOLVED:
        x = np.array(sol.x)
        G = hmat(x[:9])
        out['G'] = G
        out['value'] = -sol.obj_val
        if use_t:
            out['t'] = float(x[tid])
        z = np.array(sol.z)
        out['word_duals'] = z[word_row0:word_row0 + 9 * nwd].reshape(nwd, 9)
    else:
        z = np.array(sol.z)
        out['word_duals'] = z[word_row0:word_row0 + 9 * nwd].reshape(nwd, 9) if len(z) else None
        out['tr_dual'] = float(z[0]) if len(z) else None
    out['widx'] = widx
    return out


def _solve_scs(A, b, q, cones, nzero, nwd, m, use_t, word_row0, widx):
    """Cross-check path: same data, SCS (first-order) solver.  SOC-only problems
    (objective 'feas' or 'support')."""
    import scs
    assert not use_t, 'SCS path implemented for SOC-only problems'
    nsoc = len(cones) - 1
    data = {'A': A.tocsc(), 'b': b, 'c': q}
    cone = {'z': nzero, 'q': [4] * nsoc}
    solver = scs.SCS(data, cone, verbose=False, eps_abs=1e-7, eps_rel=1e-7, max_iters=50000, time_limit_secs=20)
    sol = solver.solve()
    status = sol['info']['status']
    out = {'status': status, 'iters': sol['info']['iter'], 'widx': widx}
    if status in ('solved', 'solved_inaccurate'):
        x = sol['x']
        out['G'] = hmat(x[:9])
        out['value'] = -float(q @ x)
    return out


def word_test(geo, G, wi, tol=1e-9):
    """Is G in K(w)?  Returns (feasible, status)."""
    w = geo.words[wi]
    m = geo.m
    nvar = 4 * m
    rows, cols, vals, b = [], [], [], []
    for x in range(m):
        Bm = geo.B[(x, w[x])]
        for i in range(9):
            for j in range(4):
                if Bm[i, j] != 0.0:
                    rows.append(i); cols.append(4 * x + j); vals.append(Bm[i, j])
    b.extend(list(hvec(G)))
    r = 9
    cones = [clarabel.ZeroConeT(9)]
    for x in range(m):
        for j in range(4):
            rows.append(r + j); cols.append(4 * x + j); vals.append(-1.0)
            b.append(0.0)
        r += 4
        cones.append(clarabel.SecondOrderConeT(4))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = _settings(tol=tol)
    solver = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st)
    sol = solver.solve()
    status = str(sol.status).split('.')[-1]
    return status in SOLVED, status


def word_margin(geo, G, wi):
    """min tr(G H) over H in K(w)^*, ||H||_F-like norm <= 1 (norm on vec with
    DW weights).  >= 0 (up to tolerance) iff G in K(w).  Returns value."""
    w = geo.words[wi]
    m = geo.m
    # variables h (9).  constraints: for each x, U^dag H U >= 0 (2x2 Herm, SOC),
    # norm: |(sqrt(DW) h)| <= 1 (SOC 10).
    nvar = 9
    rows, cols, vals, b = [], [], [], []
    r = 0
    cones = []
    for x in range(m):
        U = geo.U[(x, w[x])]
        # compression entries as linear functions of h: p = u1^dag H u1, s = u2^dag H u2, z = u1^dag H u2
        # SOC: (p + s, p - s, 2 Re z, 2 Im z)
        lin = np.zeros((4, 9))
        for k in range(9):
            e = np.zeros(9); e[k] = 1.0
            Hk = hmat(e)
            p = (U[:, 0].conj() @ Hk @ U[:, 0]).real
            s_ = (U[:, 1].conj() @ Hk @ U[:, 1]).real
            z = U[:, 0].conj() @ Hk @ U[:, 1]
            lin[:, k] = [p + s_, p - s_, 2 * z.real, 2 * z.imag]
        for i in range(4):
            for k in range(9):
                if lin[i, k] != 0:
                    rows.append(r + i); cols.append(k); vals.append(-lin[i, k])
            b.append(0.0)
        r += 4
        cones.append(clarabel.SecondOrderConeT(4))
    # norm cone: (1, sqrt(DW) h)
    b.append(1.0)
    r0 = r
    r += 1
    for k in range(9):
        rows.append(r + k); cols.append(k); vals.append(-np.sqrt(DW[k]))
        b.append(0.0)
    r += 9
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    q = DW * hvec(G)
    st = _settings()
    solver = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st)
    sol = solver.solve()
    return float(sol.obj_val), str(sol.status).split('.')[-1]


def word_margin_H(geo, G, wi):
    """As word_margin, also returning the minimising H (a 3x3 Hermitian matrix in
    K(w)^*): if the value is negative, tr(H G') >= 0 is a valid linear cut for
    every G' in K(w), hence for all of W, that separates G."""
    w = geo.words[wi]
    m = geo.m
    nvar = 9
    rows, cols, vals, b = [], [], [], []
    r = 0
    cones = []
    for x in range(m):
        U = geo.U[(x, w[x])]
        lin = np.zeros((4, 9))
        for k in range(9):
            e = np.zeros(9); e[k] = 1.0
            Hk = hmat(e)
            p = (U[:, 0].conj() @ Hk @ U[:, 0]).real
            s_ = (U[:, 1].conj() @ Hk @ U[:, 1]).real
            z = U[:, 0].conj() @ Hk @ U[:, 1]
            lin[:, k] = [p + s_, p - s_, 2 * z.real, 2 * z.imag]
        for i in range(4):
            for k in range(9):
                if lin[i, k] != 0:
                    rows.append(r + i); cols.append(k); vals.append(-lin[i, k])
            b.append(0.0)
        r += 4
        cones.append(clarabel.SecondOrderConeT(4))
    b.append(1.0)
    r += 1
    for k in range(9):
        rows.append(r + k); cols.append(k); vals.append(-np.sqrt(DW[k]))
        b.append(0.0)
    r += 9
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    q = DW * hvec(G)
    st = _settings()
    solver = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st)
    sol = solver.solve()
    return float(sol.obj_val), hmat(np.array(sol.x)), str(sol.status).split('.')[-1]


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def schmidt_info(G):
    G = (G + G.conj().T) / 2
    ev = np.sort(np.linalg.eigvalsh(G / np.trace(G).real))[::-1]
    s = np.sqrt(np.maximum(ev, 0))
    return {'eig': ev.tolist(), 'purity': float(np.sum(ev ** 2)),
            'tri_slack': float(s[1] + s[2] - s[0]),          # condition (i): > 0 needed
            's3_over_s1': float(s[2] / s[0]) if s[0] > 0 else None,
            'dist_I3': float(np.linalg.norm(G / np.trace(G).real - np.eye(3) / 3))}
