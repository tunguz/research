#!/usr/bin/env python3
"""Independent re-implementation (verifier C2-independent) of the steered-basis
realizability objective, written from the definitions only:

  unknowns: complex 3x3 matrices M_x (columns phi_{x,i}), one per Alice setting
  used by the core; Schmidt amplitudes s = (1, s2, s3), G = diag(1, s2^2, s3^2)
  objective F = sum_x [ sum_i (|phi_{x,i}|^2 - 1)^2 + sum_{i<j} |phi_{x,i}^* phi_{x,j}|^2 ]
              + sum_{edges (u,v)} |phi_u^* G phi_v|^2
  (this is the archived real3 / track region_real objective, re-derived here).

Region (closure): s3 >= h = 1/(2m), s3 <= s2 <= 1, s2 + s3 >= 1.
Different from the track: the state is handled by BOX BOUNDS in scipy's
'trf' (trust-region reflective) solver, with variables (s3, tau):
   lo(s3) = max(s3, 1 - s3),  s2 = lo + tau (1 - lo),  s3 in [h, 1], tau in [0, 1].
tau = 0 is the triangle edge (for s3 <= 1/2), tau = 1 is s2 = 1 (g1 = g2),
s3 = h is the 2m edge.  Fixed-state mode optimizes only the matrices.
"""
import numpy as np
from scipy.optimize import least_squares


class Core:
    def __init__(self, edges, m):
        used = sorted({e[0][0] for e in edges} | {e[1][0] for e in edges})
        self.used = used
        relab = {x: k for k, x in enumerate(used)}
        self.P = len(used)
        self.edges = [((relab[a[0]], a[1]), (relab[b[0]], b[1])) for a, b in edges]
        self.m = m
        self.h = 1.0 / (2.0 * m)
        nv = self.nv = 3 * self.P
        pa, pb, kind = [], [], []
        for x in range(self.P):
            for i in range(3):
                for j in range(i, 3):
                    pa.append(3 * x + i); pb.append(3 * x + j); kind.append(0)
        for (x, i), (y, j) in self.edges:
            pa.append(3 * x + i); pb.append(3 * y + j); kind.append(1)
        self.pa = np.array(pa); self.pb = np.array(pb); self.kind = np.array(kind)
        self.diag = self.pa == self.pb
        self.off = np.where(self.diag, 1.0, 0.0)
        # residual rows: real part for every pair, imaginary part for off-diagonal pairs
        self.npair = len(pa)
        self.im_pairs = np.where(~self.diag)[0]
        self.nres = self.npair + len(self.im_pairs)

    # ---- core residual at given V (nv x 3 complex) and amplitudes s2, s3 ----
    def weights(self, s2, s3):
        g = np.array([1.0, s2 * s2, s3 * s3])
        W = np.where(self.kind[:, None] == 1, g[None, :], 1.0)
        return W, g

    def res_V(self, V, s2, s3):
        W, _ = self.weights(s2, s3)
        A = V[self.pa]; B = V[self.pb]
        c = np.sum(A.conj() * W * B, axis=1) - self.off
        return np.concatenate([c.real, c[self.im_pairs].imag])

    def F(self, V, s2, s3):
        r = self.res_V(V, s2, s3)
        return float(r @ r)

    def jac_V(self, V, s2, s3):
        """d residual / d (Re V, Im V); returns (nres, 6 nv) and d residual / d (s2, s3) (nres, 2)."""
        W, _ = self.weights(s2, s3)
        nv = self.nv
        A = V[self.pa]; B = V[self.pb]
        xa, ya, xb, yb = A.real, A.imag, B.real, B.imag
        J = np.zeros((self.nres, 6 * nv))
        rows = np.arange(self.npair)
        k3 = np.arange(3)
        ca = 3 * self.pa[:, None] + k3   # columns of Re phi_a
        cb = 3 * self.pb[:, None] + k3
        # Re c = sum w (xa xb + ya yb)
        R = np.repeat(rows, 3).reshape(-1, 3)
        np.add.at(J, (R, ca), W * xb)
        np.add.at(J, (R, 3 * nv + ca), W * yb)
        np.add.at(J, (R, cb), W * xa)
        np.add.at(J, (R, 3 * nv + cb), W * ya)
        # Im c = sum w (xa yb - ya xb)
        ip = self.im_pairs
        Ri = np.repeat(self.npair + np.arange(len(ip)), 3).reshape(-1, 3)
        Wi = W[ip]
        np.add.at(J, (Ri, ca[ip]), Wi * yb[ip])
        np.add.at(J, (Ri, 3 * nv + ca[ip]), -Wi * xb[ip])
        np.add.at(J, (Ri, cb[ip]), -Wi * ya[ip])
        np.add.at(J, (Ri, 3 * nv + cb[ip]), Wi * xa[ip])
        # state derivative: only edge rows depend on g; dg1/ds2 = 2 s2, dg2/ds3 = 2 s3
        prod = A.conj() * B          # (npair, 3)
        isedge = (self.kind == 1)
        dc_ds2 = np.where(isedge, prod[:, 1] * 2 * s2, 0.0)
        dc_ds3 = np.where(isedge, prod[:, 2] * 2 * s3, 0.0)
        Js = np.zeros((self.nres, 2))
        Js[:self.npair, 0] = dc_ds2.real; Js[:self.npair, 1] = dc_ds3.real
        Js[self.npair:, 0] = dc_ds2[ip].imag; Js[self.npair:, 1] = dc_ds3[ip].imag
        return J, Js

    # ---- packing ----
    def unpack_V(self, z):
        nv = self.nv
        return (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)

    def pack_V(self, V):
        return np.concatenate([V.real.ravel(), V.imag.ravel()])

    # ---- state map (s3, tau) -> (s2, s3) ----
    @staticmethod
    def s2_of(s3, tau):
        lo = max(s3, 1.0 - s3)
        s2 = lo + tau * (1.0 - lo)
        if s3 <= 0.5:
            ds2_ds3 = -(1.0 - tau)
            ds2_dtau = s3
        else:
            ds2_ds3 = (1.0 - tau)
            ds2_dtau = 1.0 - s3
        return s2, ds2_ds3, ds2_dtau

    @staticmethod
    def tau_of(s2, s3):
        lo = max(s3, 1.0 - s3)
        if 1.0 - lo <= 0:
            return 0.0
        return float(np.clip((s2 - lo) / (1.0 - lo), 0.0, 1.0))

    # ---- free-state problem ----
    def fun_free(self, z):
        V = self.unpack_V(z)
        s3, tau = z[-2], z[-1]
        s2, _, _ = self.s2_of(s3, tau)
        return self.res_V(V, s2, s3)

    def jac_free(self, z):
        V = self.unpack_V(z)
        s3, tau = z[-2], z[-1]
        s2, d23, d2t = self.s2_of(s3, tau)
        J, Js = self.jac_V(V, s2, s3)
        Jst = np.zeros((self.nres, 2))
        Jst[:, 0] = Js[:, 1] + Js[:, 0] * d23
        Jst[:, 1] = Js[:, 0] * d2t
        return np.concatenate([J, Jst], axis=1)

    def bounds_free(self):
        n = 6 * self.nv
        lb = np.concatenate([np.full(n, -np.inf), [self.h, 0.0]])
        ub = np.concatenate([np.full(n, np.inf), [1.0, 1.0]])
        return lb, ub

    def random_V(self, rng):
        V = []
        for _ in range(self.P):
            Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Q, R = np.linalg.qr(Z)
            Q = Q * (np.diag(R) / np.abs(np.diag(R)))   # Haar
            V.extend(Q.T)                               # rows of V = columns of Q
        return np.array(V)

    def random_state(self, rng):
        h = self.h
        if rng.random() < 0.5:
            s3 = h * np.exp(rng.random() * np.log(1.0 / h))   # log-uniform in [h, 1]
        else:
            s3 = rng.uniform(h, 1.0)
        tau = rng.random()
        return s3, tau

    def solve_free(self, rng=None, z0=None, max_nfev=2000, method='trf'):
        if z0 is None:
            V = self.random_V(rng)
            s3, tau = self.random_state(rng)
            z0 = np.concatenate([self.pack_V(V), [s3, tau]])
        lb, ub = self.bounds_free()
        z0 = np.clip(z0, lb, ub)
        # keep strictly feasible start for trf
        z0[-2] = min(max(z0[-2], self.h + 1e-12), 1.0 - 1e-12)
        z0[-1] = min(max(z0[-1], 1e-12), 1.0 - 1e-12)
        res = least_squares(self.fun_free, z0, jac=self.jac_free, bounds=(lb, ub), method=method,
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=max_nfev, x_scale='jac')
        z = res.x
        s3, tau = z[-2], z[-1]
        s2, _, _ = self.s2_of(s3, tau)
        F = float(res.fun @ res.fun)
        return F, z, (1.0, s2, s3), res.nfev

    # ---- fixed-state problem ----
    def solve_fixed(self, s2, s3, rng=None, V0=None, max_nfev=3000, method='trf'):
        if V0 is None:
            V0 = self.random_V(rng)
        z0 = self.pack_V(V0)
        fun = lambda z: self.res_V(self.unpack_V(z), s2, s3)
        jac = lambda z: self.jac_V(self.unpack_V(z), s2, s3)[0]
        res = least_squares(fun, z0, jac=jac, method=method, xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=max_nfev)
        return float(res.fun @ res.fun), res.x, res.nfev

    def active(self, s, tol=1e-6):
        _, s2, s3 = s
        act = []
        if s2 + s3 - 1.0 < tol:
            act.append('triangle')
        if s3 - self.h < tol:
            act.append('2m')
        if 1.0 - s2 < tol:
            act.append('g1=g2')
        if s2 - s3 < tol:
            act.append('g2=g3')
        return act


def decode_track_z(core, z, m):
    """Decode a track z_best (layout [Re V, Im V, a, b], closed bilinear map) -- used ONLY to
    read the track's reported point and re-evaluate it with this file's own objective."""
    nv = core.nv
    V = (np.asarray(z[:3 * nv]) + 1j * np.asarray(z[3 * nv:6 * nv])).reshape(nv, 3)
    a, b = z[6 * nv], z[6 * nv + 1]
    u, v = np.sin(a) ** 2, np.sin(b) ** 2
    h = 1.0 / (2 * m)
    P00, P10, P11, P01 = np.array([.5, .5]), np.array([1 - h, h]), np.array([1., h]), np.array([1., 1.])
    s = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
    return V, float(s[0]), float(s[1])


if __name__ == '__main__':
    # finite-difference Jacobian self-test
    rng = np.random.default_rng(1)
    edges = [[[1, 0], [3, 0]], [[1, 1], [2, 1]], [[1, 2], [2, 1]], [[2, 0], [3, 0]], [[2, 2], [3, 0]]]
    c = Core(edges, 15)
    z = np.concatenate([c.pack_V(c.random_V(rng) + 0.1 * rng.normal(size=(9, 3))), [0.2, 0.3]])
    J = c.jac_free(z)
    eps = 1e-7
    Jn = np.zeros_like(J)
    for k in range(len(z)):
        dz = np.zeros_like(z); dz[k] = eps
        Jn[:, k] = (c.fun_free(z + dz) - c.fun_free(z - dz)) / (2 * eps)
    print('free jac max err', np.max(np.abs(J - Jn)))
    z2 = z.copy(); z2[-2] = 0.7
    J = c.jac_free(z2)
    for k in range(len(z2)):
        dz = np.zeros_like(z2); dz[k] = eps
        Jn[:, k] = (c.fun_free(z2 + dz) - c.fun_free(z2 - dz)) / (2 * eps)
    print('free jac max err (s3>1/2)', np.max(np.abs(J - Jn)))
    # objective check vs direct formula
    V = c.unpack_V(z); s2, _, _ = c.s2_of(z[-2], z[-1]); s3 = z[-2]
    G = np.diag([1, s2 ** 2, s3 ** 2])
    Fd = 0.0
    for x in range(c.P):
        M = V[3 * x:3 * x + 3].T
        H = M.conj().T @ M - np.eye(3)
        Fd += sum(H[i, i].real ** 2 for i in range(3)) + sum(abs(H[i, j]) ** 2 for i in range(3) for j in range(i + 1, 3))
    for (x, i), (y, j) in c.edges:
        Fd += abs(V[3 * x + i].conj() @ G @ V[3 * y + j]) ** 2
    print('F direct', Fd, 'F code', c.F(V, s2, s3))
