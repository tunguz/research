#!/usr/bin/env python3
"""Independent numerical realizer for G-adjacency graphs (verification of claim C8, track B2).

Written from scratch (does not import nonmax/real3.py).  Unknowns: complex 3x3 Alice bases
(rows = vectors phi_{x,i}, orthonormality imposed as residuals) and G = diag(1, e^{l1}, e^{l2}).
Two different methods are offered:
  method 'lm'  : MINPACK Levenberg-Marquardt, l_j = S*sin(t_j)  (real3 uses S*tanh(t) instead)
  method 'trf' : trust-region reflective with hard box bounds |l_j| <= S (no reparametrization)
Residuals: phi_a^* phi_b - delta_ab inside a setting; phi_u^* G phi_v for every required edge.
Squared residual below TOL = 1e-20 is called 'realizable' (same threshold as the track).
"""
import numpy as np
from scipy.optimize import least_squares

TOL = 1e-20


class Prob:
    def __init__(self, P, edges, S, method='lm'):
        self.P, self.N, self.S, self.method = P, 3 * P, float(S), method
        A, B, K, T = [], [], [], []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    A.append(3 * x + i); B.append(3 * x + j); K.append(0); T.append(1.0 if i == j else 0.0)
        for (x, i), (y, j) in edges:
            A.append(3 * x + i); B.append(3 * y + j); K.append(1); T.append(0.0)
        self.A, self.B, self.K, self.T = map(np.array, (A, B, K, T))
        self.offd = np.nonzero(self.A != self.B)[0]
        self.np_ = len(A)
        self.m = self.np_ + len(self.offd)
        self.nv = 6 * self.N
        self.n = self.nv + 2
        # Jacobian sparsity: per pair 14 columns (Re a, Im a, Re b, Im b, l1, l2)
        N = self.N
        k3 = np.arange(3)
        cols = np.concatenate([3 * self.A[:, None] + k3, 3 * N + 3 * self.A[:, None] + k3,
                               3 * self.B[:, None] + k3, 3 * N + 3 * self.B[:, None] + k3,
                               np.tile(np.array([6 * N, 6 * N + 1]), (self.np_, 1))], axis=1)
        self.cols_re = cols.ravel()
        self.rows_re = np.repeat(np.arange(self.np_), 14)
        self.cols_im = cols[self.offd].ravel()
        self.rows_im = np.repeat(self.np_ + np.arange(len(self.offd)), 14)

    def unpack(self, z):
        N = self.N
        V = z[:3 * N].reshape(N, 3) + 1j * z[3 * N:6 * N].reshape(N, 3)
        t = z[6 * N:6 * N + 2]
        if self.method == 'lm':
            l = self.S * np.sin(t)
            dl = self.S * np.cos(t)
        else:
            l = t.copy()
            dl = np.ones(2)
        g = np.array([1.0, np.exp(l[0]), np.exp(l[1])])
        return V, g, l, dl

    def fun(self, z):
        V, g, l, dl = self.unpack(z)
        W = np.where(self.K[:, None] == 1, g[None, :], 1.0)
        f = np.sum(np.conj(V[self.A]) * W * V[self.B], axis=1) - self.T
        r = np.concatenate([f.real, f[self.offd].imag])
        if self.method == 'lm' and len(r) < self.n:
            r = np.concatenate([r, np.zeros(self.n - len(r))])
        return r

    def jac(self, z):
        V, g, l, dl = self.unpack(z)
        N = self.N
        m = max(self.m, self.n) if self.method == 'lm' else self.m
        J = np.zeros((m, self.n))
        W = np.where(self.K[:, None] == 1, g[None, :], 1.0)
        Va, Vb = V[self.A], V[self.B]
        dRa = W * Vb
        dIa = -1j * W * Vb
        dRb = W * np.conj(Va)
        dIb = 1j * W * np.conj(Va)
        # d f / d l_j for G pairs: conj(a_{j+1}) g_{j+1} b_{j+1} * dl_j
        dL = np.zeros((self.np_, 2), dtype=complex)
        Gp = self.K == 1
        for j in range(2):
            dL[Gp, j] = np.conj(Va[Gp, j + 1]) * g[j + 1] * Vb[Gp, j + 1] * dl[j]
        VALS = np.concatenate([dRa, dIa, dRb, dIb, dL], axis=1)
        np.add.at(J, (self.rows_re, self.cols_re), VALS.real.ravel())
        np.add.at(J, (self.rows_im, self.cols_im), VALS[self.offd].imag.ravel())
        return J

    def start(self, rng):
        V = []
        for x in range(self.P):
            Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Q, R = np.linalg.qr(Z)
            Q = Q * (np.diag(R) / np.abs(np.diag(R)))
            V.extend(Q.T)
        V = np.array(V)
        lam = rng.uniform(-0.8, 0.8, size=2) * self.S      # target log-ratios
        if self.method == 'lm':
            t = np.arcsin(np.clip(lam / self.S, -1, 1))
        else:
            t = lam
        return np.concatenate([V.real.ravel(), V.imag.ravel(), t])

    def solve(self, seed, max_nfev=1500):
        rng = np.random.default_rng(seed)
        z0 = self.start(rng)
        if self.method == 'lm':
            res = least_squares(self.fun, z0, jac=self.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                                max_nfev=max_nfev)
        else:
            lb = np.full(self.n, -np.inf); ub = np.full(self.n, np.inf)
            lb[-2:] = -self.S; ub[-2:] = self.S
            res = least_squares(self.fun, z0, jac=self.jac, method='trf', bounds=(lb, ub), xtol=1e-15,
                                ftol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        V, g, l, _ = self.unpack(res.x)
        return float(np.sum(res.fun ** 2)), V, g, l


def plain_residual2(P, edges, V, g):
    """Loop-based recomputation of the squared residual (guards against vectorization bugs)."""
    s = 0.0
    for x in range(P):
        for i in range(3):
            for j in range(3):
                ip = sum(np.conj(V[3 * x + i][k]) * V[3 * x + j][k] for k in range(3))
                tgt = 1.0 if i == j else 0.0
                if i <= j:
                    s += abs(ip - tgt) ** 2 if i < j else (ip.real - tgt) ** 2
    for (x, i), (y, j) in edges:
        ip = sum(np.conj(V[3 * x + i][k]) * g[k] * V[3 * y + j][k] for k in range(3))
        s += abs(ip) ** 2
    return float(s)


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1)
