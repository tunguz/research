#!/usr/bin/env python3
"""Independent re-implementation (no import of track code) of the steered-basis
G-adjacency realizability residual, with my own parametrization of the Schmidt region.

Unknowns: complex vectors phi_{x,i} (P settings x 3), free (orthonormality enforced by residuals,
same residual system as the track so values are comparable), plus the state.
State: s1 = 1, g = (1, s2^2, s3^2).  Modes:
  'fixed'  : (s2, s3) given.
  'region' : my own parametrization of the closed region {1 >= s2 >= s3 >= h, s2 + s3 >= 1},
             h = 1/(2m):  s3 = h + (1-h) sin^2 p,  lo = max(s3, 1-s3),  s2 = lo + (1-lo) sin^2 q.
             q = 0 is the (excluded) triangle edge when s3 < 1/2, p = 0 is the 2m edge.
Residuals: Re/Im of phi_a^* phi_b - delta_ab within each setting (a <= b), Re/Im of phi_a^* G phi_b
for each edge.  Analytic Jacobian.  Solver: scipy least_squares 'lm' (rows zero-padded to >= cols).
"""
import numpy as np
from scipy.optimize import least_squares


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {x: k for k, x in enumerate(parts)}
    return [((mp[a[0]], a[1]), (mp[b[0]], b[1])) for a, b in edges], len(parts), parts


class Prob:
    def __init__(self, P, edges, mode='region', m=13, s23=None):
        self.P, self.mode, self.m = P, mode, m
        self.h = 1.0 / (2 * m)
        self.s23 = s23
        nv = self.nv = 3 * P
        pairs = []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    pairs.append((0, 3 * x + i, 3 * x + j, 1.0 if i == j else 0.0))
        for (x, i), (y, j) in edges:
            pairs.append((1, 3 * x + i, 3 * y + j, 0.0))
        self.kind = np.array([p[0] for p in pairs])
        self.ia = np.array([p[1] for p in pairs])
        self.ib = np.array([p[2] for p in pairs])
        self.off = np.array([p[3] for p in pairs])
        self.nd = self.ia != self.ib
        self.npar = 2 if mode == 'region' else 0
        self.n = 6 * nv + self.npar
        self.nrow = len(pairs) + int(self.nd.sum())
        self.mpad = max(self.nrow, self.n)

    def state(self, t):
        if self.mode == 'fixed':
            s2, s3 = self.s23
            return np.array([1.0, s2 * s2, s3 * s3]), None, (s2, s3)
        p, q = t
        h = self.h
        sp, sq = np.sin(p) ** 2, np.sin(q) ** 2
        s3 = h + (1 - h) * sp
        ds3p = (1 - h) * np.sin(2 * p)
        if s3 < 0.5:
            lo, dlo = 1 - s3, -1.0
        else:
            lo, dlo = s3, 1.0
        s2 = lo + (1 - lo) * sq
        ds2p = dlo * ds3p * (1 - sq)
        ds2q = (1 - lo) * np.sin(2 * q)
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.zeros((2, 3))
        dg[0, 1] = 2 * s2 * ds2p
        dg[1, 1] = 2 * s2 * ds2q
        dg[0, 2] = 2 * s3 * ds3p
        return g, dg, (s2, s3)

    def split(self, z):
        nv = self.nv
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        return V, z[6 * nv:]

    def fun(self, z):
        V, t = self.split(z)
        g, _, _ = self.state(t)
        W = np.where(self.kind[:, None] == 1, g[None, :], 1.0)
        val = np.sum(V[self.ia].conj() * W * V[self.ib], axis=1) - self.off
        r = np.zeros(self.mpad)
        npair = len(self.ia)
        r[:npair] = val.real
        r[npair:npair + int(self.nd.sum())] = val[self.nd].imag
        return r

    def jac(self, z):
        V, t = self.split(z)
        g, dg, _ = self.state(t)
        nv = self.nv
        npair = len(self.ia)
        W = np.where(self.kind[:, None] == 1, g[None, :], 1.0)
        J = np.zeros((self.mpad, self.n), dtype=complex)
        A = V[self.ia].conj()
        B = V[self.ib]
        rows = np.arange(npair)
        for k in range(3):
            # d/dX[a,k] = W B ; d/dY[a,k] = -i W B ; d/dX[b,k] = W conj(A) ... (A already conj)
            np.add.at(J, (rows, 3 * self.ia + k), W[:, k] * B[:, k])
            np.add.at(J, (rows, 3 * nv + 3 * self.ia + k), -1j * W[:, k] * B[:, k])
            np.add.at(J, (rows, 3 * self.ib + k), W[:, k] * A[:, k])
            np.add.at(J, (rows, 3 * nv + 3 * self.ib + k), 1j * W[:, k] * A[:, k])
        if self.mode == 'region':
            isg = (self.kind == 1)
            for l in range(2):
                dv = np.sum(A * dg[l][None, :] * B, axis=1)
                J[rows[isg], 6 * nv + l] = dv[isg]
        Jr = np.zeros((self.mpad, self.n))
        Jr[:npair] = J[:npair].real
        Jr[npair:npair + int(self.nd.sum())] = J[:npair][self.nd].imag
        return Jr

    def cost(self, z):
        return float(np.sum(self.fun(z) ** 2))

    def start(self, rng):
        V = []
        for _ in range(self.P):
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            V.extend(Q.T)
        V = np.array(V)
        z = [V.real.ravel(), V.imag.ravel()]
        if self.mode == 'region':
            z.append(rng.uniform(0, np.pi, size=2))
        return np.concatenate(z)

    def solve(self, seed=None, nfev=2000, z0=None):
        if z0 is None:
            z0 = self.start(np.random.default_rng(seed))
        r = least_squares(self.fun, z0, jac=self.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                          max_nfev=nfev)
        return self.cost(r.x), r.x

    def info(self, z):
        _, t = self.split(z)
        _, _, (s2, s3) = self.state(t)
        return {'s2': float(s2), 's3': float(s3), 'tri_slack': float(s2 + s3 - 1), 'bnd_slack': float(s3 - self.h),
                'g1g2_slack': float(1 - s2)}


def check_jac(seed=0):
    rng = np.random.default_rng(seed)
    edges = [((0, 0), (1, 1)), ((0, 2), (1, 0)), ((1, 2), (2, 1))]
    for mode in ('region', 'fixed'):
        pb = Prob(3, edges, mode, 13, (0.97, 0.05))
        z = pb.start(rng)
        J = pb.jac(z)
        eps = 1e-7
        Jn = np.zeros_like(J)
        for k in range(pb.n):
            dz = np.zeros(pb.n)
            dz[k] = eps
            Jn[:, k] = (pb.fun(z + dz) - pb.fun(z - dz)) / (2 * eps)
        print(mode, 'max |J - Jnum| =', np.max(np.abs(J - Jn)))


if __name__ == '__main__':
    check_jac()
