#!/usr/bin/env python3
"""Independent re-implementation (verifier C4) of the admissible-marginal set
W = {G Hermitian, tr G = 1 : G in K_w for every Alice word w},
K_w = sum_{a in w} PSD(a^perp)   (cones of PSD matrices supported on a^perp).

Own code, written from the definitions only:
  * own generation of the 57 E57 rays and their orthonormal bases (same
    enumeration order as the archived library, cross-checked separately);
  * orthonormal (Frobenius-isometric) real coordinates for Herm(3);
  * separation oracle = Frobenius DISTANCE from G to K_w (an SOCP), with a
    prefix tree (K_prefix is contained in K_word, so dist(G, K_word) <=
    dist(G, K_prefix); prune when the prefix distance is below tol);
  * relaxation master over a word subset S (SOC form of 2x2 Hermitian PSD);
  * independent seeds / initial word sets.
Numerical (floating point interior-point solves with Clarabel)."""
import itertools
import os

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'

import numpy as np
from scipy import sparse
import clarabel

SQ2 = np.sqrt(2.0)


# ---------------------------------------------------------------- library
def e57_rays():
    vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        n = np.linalg.norm(v)
        if n < 1e-9:
            continue
        v = v / n
        if any(abs(abs(np.vdot(r, v)) - 1.0) < 1e-9 for r in rays):
            continue
        rays.append(v)
    return rays


def e57_bases(rays):
    R = np.array(rays)
    O = np.abs(R.conj() @ R.T) < 1e-9
    n = len(rays)
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i, j]:
                continue
            for k in range(j + 1, n):
                if O[i, k] and O[j, k]:
                    out.append((i, j, k))
    return out


# ---------------------------------------------------------------- coordinates
def h2x(M):
    """Hermitian 3x3 -> R^9, isometric for the Frobenius inner product."""
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     SQ2 * M[0, 1].real, SQ2 * M[0, 1].imag,
                     SQ2 * M[0, 2].real, SQ2 * M[0, 2].imag,
                     SQ2 * M[1, 2].real, SQ2 * M[1, 2].imag])


def x2h(x):
    M = np.zeros((3, 3), complex)
    M[0, 0], M[1, 1], M[2, 2] = x[0], x[1], x[2]
    for t, (k, l) in enumerate(((0, 1), (0, 2), (1, 2))):
        z = (x[3 + 2 * t] + 1j * x[4 + 2 * t]) / SQ2
        M[k, l] = z
        M[l, k] = np.conj(z)
    return M


def gellmann16():
    """16 directions +-D_k, D_k a Frobenius-orthonormal basis of traceless Herm(3)
    (same ordering as the track: diag(1,-1,0), diag(1,1,-2), then for (0,1),(0,2),(1,2)
    the real symmetric and the imaginary antisymmetric element)."""
    D = [np.diag([1, -1, 0]).astype(complex) / SQ2, np.diag([1, 1, -2]).astype(complex) / np.sqrt(6)]
    for (k, l) in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), complex); M[k, l] = M[l, k] = 1 / SQ2; D.append(M)
        M = np.zeros((3, 3), complex); M[k, l] = 1j / SQ2; M[l, k] = -1j / SQ2; D.append(M)
    out = []
    for k, M in enumerate(D):
        for s in (1, -1):
            out.append((k, s, h2x(s * M)))
    return out


def perp_basis(a):
    a = np.asarray(a, complex)
    a = a / np.linalg.norm(a)
    # complete a to a unitary by QR of [a | e1 e2 e3]
    Q, _ = np.linalg.qr(np.column_stack([a, np.eye(3)]))
    B = Q[:, 1:3]
    # make exactly orthogonal to a
    B = B - np.outer(a, a.conj() @ B)
    B, _ = np.linalg.qr(B)
    assert np.abs(a.conj() @ B).max() < 1e-12
    return B


def ray_map(a):
    """9x4 matrix: u (SOC coords of a 2x2 Hermitian X) -> h2x(B X B^dag), B basis of a^perp.
    X(u) = [[(u0+u1)/2, (u2+i u3)/2], [(u2-i u3)/2, (u0-u1)/2]];  X >= 0 iff u in SOC4."""
    B = perp_basis(a)
    cols = []
    for j in range(4):
        u = np.zeros(4); u[j] = 1
        X = np.array([[(u[0] + u[1]) / 2, (u[2] + 1j * u[3]) / 2],
                      [(u[2] - 1j * u[3]) / 2, (u[0] - u[1]) / 2]])
        cols.append(h2x(B @ X @ B.conj().T))
    return np.array(cols).T


class Config:
    def __init__(self, idx, rays=None, bases=None):
        if rays is None:
            rays = e57_rays()
        if bases is None:
            bases = e57_bases(rays)
        self.idx = list(idx)
        self.rays = rays
        self.bases = [bases[b] for b in idx]
        self.m = len(idx)
        used = sorted(set(r for b in self.bases for r in b))
        self.M = {r: ray_map(rays[r]) for r in used}
        self.cache = {}
        self.calls = 0
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.tol_gap_abs = 1e-10
        st.tol_gap_rel = 1e-10
        st.tol_feas = 1e-10
        st.max_iter = 200
        self.st = st

    def word_rays(self, w):
        return tuple(sorted(set(self.bases[x][o] for x, o in enumerate(w))))

    # ------------------------------------------------ distance oracle
    def dist(self, rays, g):
        """Frobenius distance from G (coords g) to K = sum_{r in rays} PSD(r^perp)."""
        r = len(rays)
        n = 1 + 4 * r
        A = np.zeros((10 + 4 * r, n))
        b = np.zeros(10 + 4 * r)
        A[0, 0] = -1.0
        for t, ray in enumerate(rays):
            A[1:10, 1 + 4 * t:5 + 4 * t] = self.M[ray]
            A[10 + 4 * t:14 + 4 * t, 1 + 4 * t:5 + 4 * t] = -np.eye(4)
        b[1:10] = g
        c = np.zeros(n); c[0] = 1.0
        cones = [clarabel.SecondOrderConeT(10)] + [clarabel.SecondOrderConeT(4)] * r
        sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, sparse.csc_matrix(A), b, cones,
                                     self.st).solve()
        self.calls += 1
        st = str(sol.status)
        if 'Solved' not in st:
            # fall back: recompute residual from returned point (still a valid upper bound
            # on the distance because any returned u in SOC gives a point of K)
            u = np.array(sol.x[1:])
            uu = u.copy()
            for t in range(r):
                blk = uu[4 * t:4 * t + 4]
                nv = np.linalg.norm(blk[1:])
                if blk[0] < nv:
                    blk[0] = nv
            Mu = sum(self.M[ray] @ uu[4 * t:4 * t + 4] for t, ray in enumerate(rays))
            return float(np.linalg.norm(g - Mu)), st
        # recompute the residual from the returned (projected-to-cone) point: an upper bound
        u = np.array(sol.x[1:])
        for t in range(r):
            blk = u[4 * t:4 * t + 4]
            nv = np.linalg.norm(blk[1:])
            if blk[0] < nv:
                blk[0] = nv
        Mu = sum(self.M[ray] @ u[4 * t:4 * t + 4] for t, ray in enumerate(rays)) if r else np.zeros(9)
        return float(np.linalg.norm(g - Mu)), st

    def check(self, g, tol, min_depth=3, cache=None):
        """All words with dist(G, K_w) > tol, by DFS with prefix pruning.
        Returns (list of (dist, word) sorted decreasing, nodes_tested, max_dist_over_words_reached)."""
        if cache is None:
            cache = {}
        out = []
        m = self.m
        stats = {'tested': 0}

        def d_of(rs):
            key = rs
            if key not in cache:
                cache[key] = self.dist(list(rs), g)[0]
                stats['tested'] += 1
            return cache[key]

        def rec(x, rs, word):
            if x >= min_depth:
                key = tuple(sorted(set(rs)))
                d = d_of(key)
                if d <= tol:
                    return
                if x == m:
                    out.append((d, tuple(word)))
                    return
            for o in range(3):
                rec(x + 1, rs + [self.bases[x][o]], word + [o])
        rec(0, [], [])
        out.sort(reverse=True)
        return out, stats['tested']

    def all_word_dists(self, g):
        """dist(G, K_w) for all 3^m words (no pruning)."""
        cache = {}
        res = []
        for w in itertools.product(range(3), repeat=self.m):
            key = self.word_rays(w)
            if key not in cache:
                cache[key] = self.dist(list(key), g)[0]
            res.append(cache[key])
        return np.array(res)

    # ------------------------------------------------ relaxation master
    def master(self, S, d, extra_psd=False):
        """max <d, g> s.t. tr G = 1, G in K_w for w in S.  Returns (value, g, status)."""
        blocks = [self.word_rays(w) for w in S]
        nr = sum(len(bk) for bk in blocks)
        n = 9 + 4 * nr
        rows, cols, vals = [], [], []
        beq = []
        row = 0
        off = 9
        for bk in blocks:
            # sum_a M_a u_a - g = 0
            for i in range(9):
                rows.append(row + i); cols.append(i); vals.append(-1.0)
            for ray in bk:
                Mr = self.M[ray]
                for i in range(9):
                    for j in range(4):
                        if Mr[i, j] != 0.0:
                            rows.append(row + i); cols.append(off + j); vals.append(Mr[i, j])
                off += 4
            row += 9
            beq += [0.0] * 9
        for i in range(3):
            rows.append(row); cols.append(i); vals.append(1.0)
        beq.append(1.0)
        row += 1
        neq = row
        # SOC rows: s = u  ->  -u + s = 0
        for t in range(nr):
            for j in range(4):
                rows.append(row + j); cols.append(9 + 4 * t + j); vals.append(-1.0)
            row += 4
        A = sparse.csc_matrix((vals, (rows, cols)), shape=(row, n))
        b = np.concatenate([np.array(beq), np.zeros(4 * nr)])
        cones = [clarabel.ZeroConeT(neq)] + [clarabel.SecondOrderConeT(4)] * nr
        c = np.zeros(n); c[:9] = -d
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        st.max_iter = 300
        sol = clarabel.DefaultSolver(sparse.csc_matrix((n, n)), c, A, b, cones, st).solve()
        g = np.array(sol.x[:9])
        return float(d @ g), g, str(sol.status)
