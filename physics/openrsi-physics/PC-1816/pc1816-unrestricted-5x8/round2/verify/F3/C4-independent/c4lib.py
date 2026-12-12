#!/usr/bin/env python3
"""C4 independent re-check (own code; nothing imported from the track).

W = {G PSD, Tr G = 1 : for every Alice word w, G = sum_x X_{w,x},
     X_{w,x} PSD with X_{w,x} a_{x,w_x} = 0}.

Configurations are rebuilt here from the exponent vectors e of each
diag(zeta^e) F copy (zeta = exp(2 pi i / n), n = 6 or 12), read off the first
vector of each basis in the track's cfg json and then reconstructed exactly
(every spec vector is checked against the reconstruction).  Steered rays are
conj(u) (irrelevant for W up to complex conjugation of G).

Two formulations, both written here:
  * PRIMAL  max c.g  over (G, Y_{w,x})  -> feasible points (lower bounds), residual-checked in numpy
  * DUAL    min t  s.t. t I - C - sum_w H_w PSD,  U_x^dag H_w U_x PSD (all x)
           -> any H_w with PSD compressions gives  h(C) <= lambda_max(C + sum_w H_w);
           the solver output is repaired (H_w += delta_w I) and the bound is evaluated in numpy
           with explicit floating-point margins.
Label: numerical (solver), with the dual bounds being floating-point certificates.
"""
import itertools
import json
import os

import numpy as np
import scipy.sparse as sp

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
FAM = ROOT + '/round2/fourier/family'
OUT = ROOT + '/round2/verify/F3/C4-independent'

# my own Hermitian coordinates: (H00, H11, H22, Re H01, Im H01, Re H02, Im H02, Re H12, Im H12)
PAIRS = [(0, 1), (0, 2), (1, 2)]


def herm_from_vec(v):
    H = np.zeros((3, 3), dtype=complex)
    H[0, 0], H[1, 1], H[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(PAIRS):
        H[i, j] = v[3 + 2 * k] + 1j * v[4 + 2 * k]
        H[j, i] = np.conj(H[i, j])
    return H


def vec_from_herm(H):
    v = [H[0, 0].real, H[1, 1].real, H[2, 2].real]
    for (i, j) in PAIRS:
        v += [H[i, j].real, H[i, j].imag]
    return np.array(v)


BASIS = [herm_from_vec(np.eye(9)[i]) for i in range(9)]
# Tr(H G) = sum_i WT_i h_i g_i in these coordinates
WT = np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], dtype=float)


def gellmann():
    """the 8 Gell-Mann matrices as Hermitian 3x3 arrays"""
    L = []
    for (i, j) in PAIRS:
        M = np.zeros((3, 3), dtype=complex); M[i, j] = M[j, i] = 1; L.append(('sym%d%d' % (i, j), M))
        M = np.zeros((3, 3), dtype=complex); M[i, j] = -1j; M[j, i] = 1j; L.append(('asym%d%d' % (i, j), M))
    L.append(('l3', np.diag([1, -1, 0]).astype(complex)))
    L.append(('l8', np.diag([1, 1, -2]).astype(complex) / np.sqrt(3)))
    return L


def load_specs():
    specs = {}
    for f, n in (('cfg_mubF6.json', 6), ('cfg_mubF12_s3.json', 12)):
        for c in json.load(open(os.path.join(FAM, 'data', f))):
            specs[c['name']] = (n, c['alice'])
    return specs


def fourier():
    w = np.exp(2j * np.pi / 3)
    return np.array([[w ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)


def build(n, spec):
    """returns (list of exact bases as 3x3 arrays with columns = outcome vectors u, exponent list)."""
    F = fourier()
    sv = [[np.array([complex(*z) for z in v]) for v in B] for B in spec]
    # standard basis first
    assert all(np.allclose(np.abs(sv[0][k]), np.eye(3)[k], atol=1e-12) for k in range(3)), 'first basis not standard'
    bases = [np.eye(3, dtype=complex)]
    exps = [None]
    for B in sv[1:]:
        v0 = B[0] * np.sqrt(3)
        e = tuple(int(round(np.angle(v0[j]) / (2 * np.pi / n))) % n for j in range(3))
        D = np.diag([np.exp(2j * np.pi * ej / n) for ej in e])
        M = D @ F
        # every spec vector equals some column of M up to a phase
        for v in B:
            ov = np.abs(M.conj().T @ v)
            assert abs(ov.max() - 1) < 1e-9, ('spec vector not in reconstructed basis', e, ov)
        bases.append(M)
        exps.append(e)
    # distinct bases (as sets of rays): same basis iff |K^dag M| is a permutation matrix
    keep = []
    for M in bases:
        if not any(np.allclose(np.sort(np.abs(K.conj().T @ M), axis=None), [0] * 6 + [1] * 3, atol=1e-9) for K in keep):
            keep.append(M)
    for M in keep:
        assert np.allclose(M.conj().T @ M, np.eye(3), atol=1e-12)
    return keep, exps


def plane(a):
    """orthonormal basis (3x2) of the plane perpendicular to the unit vector a"""
    a = a / np.linalg.norm(a)
    P = np.eye(3) - np.outer(a, a.conj())
    vals, vecs = np.linalg.eigh(P)
    U = vecs[:, 1:]          # eigenvalues ~ (0, 1, 1)
    assert abs(vals[0]) < 1e-12 and np.allclose(vals[1:], 1, atol=1e-12)
    assert np.allclose(U.conj().T @ a, 0, atol=1e-13)
    return U


class Conf:
    def __init__(self, name, n, spec):
        self.name = name
        self.bases, self.exps = build(n, spec)
        self.m = len(self.bases)
        # steered rays a = conj(u)
        self.rays = [[np.conj(B[:, k]) for k in range(3)] for B in self.bases]
        self.U = [[plane(a) for a in R] for R in self.rays]
        self.words = list(itertools.product(range(3), repeat=self.m))
        # R[x][o]: 9x4 real map (p,q,r,s) -> vec(U Y U^dag), Y = [[p, r+is],[r-is, q]]
        self.Rmap = [[self._rmap(self.U[x][o]) for o in range(3)] for x in range(self.m)]
        # Mmap[x][o]: 4x9 real map vec(H) -> (Q11, Q22, Re Q12, Im Q12), Q = U^dag H U
        self.Mmap = [[self._mmap(self.U[x][o]) for o in range(3)] for x in range(self.m)]

    @staticmethod
    def _rmap(U):
        u1, u2 = U[:, 0], U[:, 1]
        mats = [np.outer(u1, u1.conj()), np.outer(u2, u2.conj()),
                np.outer(u1, u2.conj()) + np.outer(u2, u1.conj()),
                1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj())]
        return np.stack([vec_from_herm(Mt) for Mt in mats], axis=1)

    @staticmethod
    def _mmap(U):
        cols = []
        for E in BASIS:
            Q = U.conj().T @ E @ U
            cols.append([Q[0, 0].real, Q[1, 1].real, Q[0, 1].real, Q[0, 1].imag])
        return np.array(cols).T


# constant maps vec(H) -> row-major vec(Re H), vec(Im H)
REMAP = np.zeros((9, 9)); IMMAP = np.zeros((9, 9))
for _i in range(9):
    _H = BASIS[_i]
    REMAP[:, _i] = _H.real.ravel(); IMMAP[:, _i] = _H.imag.ravel()


def psd6(vexpr):
    """real 6x6 embedding [[Re, -Im],[Im, Re]] of the Hermitian matrix with coordinates vexpr (cvxpy)"""
    import cvxpy as cp
    Re = cp.reshape(REMAP @ vexpr, (3, 3), order='C')
    Im = cp.reshape(IMMAP @ vexpr, (3, 3), order='C')
    Z = cp.bmat([[Re, -Im], [Im, Re]])
    return (Z + Z.T) / 2 >> 0


# ----------------------------------------------------------------- PRIMAL
class Primal:
    """max c.g over W (or feasibility with G fixed)."""

    def __init__(self, C, fixG=None):
        import cvxpy as cp
        m, nw = C.m, len(C.words)
        rows, cols, vals = [], [], []
        for k, w in enumerate(C.words):
            for x, o in enumerate(w):
                R = C.Rmap[x][o]
                nz = np.nonzero(np.abs(R) > 1e-15)
                for i, j in zip(*nz):
                    rows.append(9 * k + i); cols.append(4 * (k * m + x) + j); vals.append(R[i, j])
        A = sp.csr_matrix((vals, (rows, cols)), shape=(9 * nw, 4 * m * nw))
        self.y = cp.Variable(4 * m * nw)
        self.g = cp.Variable(9)
        self.c = cp.Parameter(9)
        Y4 = cp.reshape(self.y, (m * nw, 4), order='C')     # row = (p, q, r, s)
        p, q, r, s = Y4[:, 0], Y4[:, 1], Y4[:, 2], Y4[:, 3]
        cons = [cp.SOC(p + q, cp.vstack([p - q, 2 * r, 2 * s]), axis=0)]
        cons += [A @ self.y == sp.kron(np.ones((nw, 1)), sp.identity(9)) @ self.g]
        # G PSD through its real 6x6 embedding [[Re, -Im],[Im, Re]]
        g = self.g
        cons += [psd6(g), g[0] + g[1] + g[2] == 1]
        if fixG is not None:
            cons += [g == vec_from_herm(fixG)]
            obj = cp.Minimize(0)
        else:
            obj = cp.Maximize(self.c @ g)
        self.prob = cp.Problem(obj, cons)
        self.C = C

    def solve(self, cvec=None, solver='CLARABEL', **kw):
        import cvxpy as cp
        if cvec is not None:
            self.c.value = np.asarray(cvec, dtype=float)
        else:
            self.c.value = np.zeros(9)
        self.prob.solve(solver=getattr(cp, solver), **kw)
        return self.prob.status

    def check(self):
        """numpy residual check of the primal point: returns (G, max residual, min eig Y, min eig G, trace)"""
        C = self.C
        m = C.m
        y = np.asarray(self.y.value).reshape(-1, 4)
        g = np.asarray(self.g.value)
        G = herm_from_vec(g)
        res = 0.0
        miny = np.inf
        for k, w in enumerate(C.words):
            S = np.zeros(9)
            for x, o in enumerate(w):
                pq = y[k * m + x]
                S += C.Rmap[x][o] @ pq
                Y = np.array([[pq[0], pq[2] + 1j * pq[3]], [pq[2] - 1j * pq[3], pq[1]]])
                miny = min(miny, np.linalg.eigvalsh(Y)[0])
            res = max(res, np.abs(S - g).max())
        return G, float(res), float(miny), float(np.linalg.eigvalsh(G)[0]), float(np.trace(G).real)


# ----------------------------------------------------------------- DUAL
class Dual:
    """min t s.t. t I - C - sum_w H_w PSD, compressions of H_w PSD on every a_{x,w_x}^perp."""

    def __init__(self, C):
        import cvxpy as cp
        m, nw = C.m, len(C.words)
        rows, cols, vals = [], [], []
        for k, w in enumerate(C.words):
            for x, o in enumerate(w):
                M = C.Mmap[x][o]
                nz = np.nonzero(np.abs(M) > 1e-15)
                for i, j in zip(*nz):
                    rows.append(4 * (k * m + x) + i); cols.append(9 * k + j); vals.append(M[i, j])
        B = sp.csr_matrix((vals, (rows, cols)), shape=(4 * m * nw, 9 * nw))
        self.h = cp.Variable(9 * nw)
        self.t = cp.Variable()
        self.cpar = cp.Parameter(9)          # vec of the direction C (Hermitian)
        Q = cp.reshape(B @ self.h, (m * nw, 4), order='C')
        q11, q22, r12, i12 = Q[:, 0], Q[:, 1], Q[:, 2], Q[:, 3]
        cons = [cp.SOC(q11 + q22, cp.vstack([q11 - q22, 2 * r12, 2 * i12]), axis=0)]
        Ssum = sp.kron(np.ones((1, nw)), sp.identity(9)) @ self.h        # vec(sum_w H_w)
        v = self.t * np.array([1, 1, 1, 0, 0, 0, 0, 0, 0]) - self.cpar - Ssum   # vec(tI - C - sum H)
        cons += [psd6(v)]
        self.prob = cp.Problem(cp.Minimize(self.t), cons)
        self.C = C

    def solve(self, Cmat, solver='CLARABEL', **kw):
        import cvxpy as cp
        self.Cmat = Cmat
        self.cpar.value = vec_from_herm(Cmat)
        self.prob.solve(solver=getattr(cp, solver), **kw)
        return self.prob.status

    def certify(self):
        """repair + evaluate the bound h(C) <= lambda_max(C + sum_w H'_w) in numpy."""
        return certify_H(self.C, self.Cmat, np.asarray(self.h.value).reshape(-1, 9))


def certify_H(C, Cmat, Hv):
    m = C.m
    tot = np.zeros((3, 3), dtype=complex)
    repair = 0.0
    normsum = 0.0
    maxneg = 0.0
    for k, w in enumerate(C.words):
        H = herm_from_vec(Hv[k])
        mu = np.inf
        for x, o in enumerate(w):
            U = C.U[x][o]
            Qm = U.conj().T @ H @ U
            Qm = (Qm + Qm.conj().T) / 2
            mu = min(mu, np.linalg.eigvalsh(Qm)[0])
        nH = np.linalg.norm(H)
        delta = max(0.0, -mu) + 1e-12 * (1 + nH)
        maxneg = max(maxneg, max(0.0, -mu))
        repair += delta
        tot += H + delta * np.eye(3)
        normsum += nH + delta
    T = Cmat + tot
    T = (T + T.conj().T) / 2
    bound = float(np.linalg.eigvalsh(T)[-1]) + 1e-12 * (1 + normsum)
    return {'bound': bound, 'repair_total': float(repair), 'max_neg_compression': float(maxneg),
            'sum_norm_H': float(normsum)}
