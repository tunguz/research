#!/usr/bin/env python3
"""Independent re-implementation (C6 check) of the steered-basis residual used by the A2 track.

Objective (same mathematical definition as region_real.Problem.cost, written from scratch):
  for every Alice setting x (columns phi_{x,0..2} of a free complex 3x3 matrix):
      phi_i^* phi_i - 1                (real, one row per i)
      phi_i^* phi_j, i < j             (real and imaginary rows)
  for every core edge ((x,i),(y,j)):
      phi_{x,i}^* G phi_{y,j}          (real and imaginary rows),   G = diag(1, s2^2, s3^2)
  cost = sum of squared rows.

Differences from the track's code: own residual/Jacobian code (loop-free bookkeeping written
independently), scipy 'trf' (x_scale='jac') instead of 'lm', a different random start
distribution (expm of random anti-Hermitian matrices around random diagonal phases, plus
random scaling), different seeds, and the state is either FIXED or minimized by an outer
1-D bounded scalar search over s2 (nested optimization) instead of joint LM.
"""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class FixedStateCore:
    def __init__(self, edges):
        self.edges, self.P = compress([tuple(map(tuple, e)) for e in edges])
        self.nv = 3 * self.P
        A, B, W, T = [], [], [], []
        for x in range(self.P):
            for i in range(3):
                for j in range(i, 3):
                    A.append(3 * x + i); B.append(3 * x + j); W.append(0); T.append(1.0 if i == j else 0.0)
        for (x, i), (y, j) in self.edges:
            A.append(3 * x + i); B.append(3 * y + j); W.append(1); T.append(0.0)
        self.A, self.B, self.W, self.T = map(np.array, (A, B, W, T))
        self.diag = self.A == self.B
        self.nterm = len(A)
        # row layout: real rows for all terms first, then imaginary rows for off-diagonal terms
        self.offd = np.where(~self.diag)[0]
        self.nrow = self.nterm + len(self.offd)
        self.nx = 6 * self.nv

    def V(self, x):
        nv = self.nv
        return (x[:3 * nv] + 1j * x[3 * nv:]).reshape(nv, 3)

    def weights(self, g):
        return np.where(self.W[:, None] == 1, np.asarray(g)[None, :], 1.0)

    def res(self, x, g):
        V = self.V(x)
        w = self.weights(g)
        val = np.sum(V[self.A].conj() * w * V[self.B], axis=1) - self.T
        return np.concatenate([val.real, val[self.offd].imag])

    def jac(self, x, g):
        V = self.V(x)
        w = self.weights(g)
        nv = self.nv
        J = np.zeros((self.nrow, self.nx))
        Ac, Bv = V[self.A].conj(), V[self.B]
        dRa = w * Bv            # d val / d Re(phi_a)
        dIa = -1j * w * Bv      # d val / d Im(phi_a)
        dRb = w * Ac            # d val / d Re(phi_b)
        dIb = 1j * w * Ac       # d val / d Im(phi_b)
        imrow = np.full(self.nterm, -1)
        imrow[self.offd] = self.nterm + np.arange(len(self.offd))
        for p in range(self.nterm):
            a, b = self.A[p], self.B[p]
            ca = np.arange(3 * a, 3 * a + 3); cb = np.arange(3 * b, 3 * b + 3)
            for part, row in ((np.real, p), (np.imag, imrow[p])):
                if row < 0:
                    continue
                J[row, ca] += part(dRa[p]); J[row, 3 * nv + ca] += part(dIa[p])
                J[row, cb] += part(dRb[p]); J[row, 3 * nv + cb] += part(dIb[p])
        return J

    def cost(self, x, g):
        r = self.res(x, g)
        return float(r @ r)

    def start(self, rng):
        V = []
        for _ in range(self.P):
            H = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            H = (H - H.conj().T) * rng.uniform(0.3, 2.0)
            U = expm(H) @ np.diag(np.exp(2j * np.pi * rng.uniform(size=3)))
            U = U * rng.uniform(0.9, 1.1)
            V.extend(U.T)
        V = np.array(V)
        return np.concatenate([V.real.ravel(), V.imag.ravel()])

    def solve_fixed(self, g, seed, max_nfev=4000, x0=None):
        rng = np.random.default_rng(seed)
        if x0 is None:
            x0 = self.start(rng)
        r = least_squares(self.res, x0, jac=self.jac, args=(g,), method='trf', x_scale='jac',
                          xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        return self.cost(r.x, g), r.x


def fd_check(core, g, seed=1):
    rng = np.random.default_rng(seed)
    x = core.start(rng)
    J = core.jac(x, g)
    h = 1e-7
    Jn = np.zeros_like(J)
    for k in range(core.nx):
        e = np.zeros(core.nx); e[k] = h
        Jn[:, k] = (core.res(x + e, g) - core.res(x - e, g)) / (2 * h)
    return float(np.max(np.abs(J - Jn)))
