#!/usr/bin/env python3
"""Independent re-check of claim C1 (track A2): archived steered-basis cores are not
realizable in the admissible Schmidt region.

Independent formulation (no code shared with real3.py / region_real.py):
  * each Alice basis is EXACTLY unitary: U_x = W_x * Cayley(A_x), W_x a fixed Haar-random
    unitary per start, A_x skew-Hermitian (9 reals), Cayley(A) = (I - A)(I + A)^{-1};
    so there are no orthonormality residuals at all;
  * state chart (c, w) in [0,1]^2 (box bounds, closed region):
        s3 = h + c (1 - h),  h = 1/(2m);   L = max(s3, 1 - s3);   s2 = L + w (1 - L);
        G = diag(1, s2^2, s3^2)
    which is exactly the closed quadrilateral 1/(2m) <= s3 <= s2 <= 1, s2 + s3 >= 1;
  * residuals: Re/Im of phi_u^* G phi_v on the core's edges only;
  * solver: scipy least_squares, method 'trf' with box bounds (and 'dogbox' option), or a
    fixed-state LM over the unitaries only.
At an exactly unitary point the objective sum |phi_u^* G phi_v|^2 coincides with the track's
objective (whose orthonormality residuals then vanish), with the same normalization g1 = 1.
So any value found here is a valid upper bound for the track's minimum as well.
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'

# basis of skew-Hermitian 3x3 matrices
EB = np.zeros((9, 3, 3), complex)
EB[0, 0, 0] = 1j
EB[5, 1, 1] = 1j
EB[8, 2, 2] = 1j
for k, (i, j) in zip((1, 3, 6), ((0, 1), (0, 2), (1, 2))):
    EB[k, i, j] = 1.0
    EB[k, j, i] = -1.0
    EB[k + 1, i, j] = 1j
    EB[k + 1, j, i] = 1j


def load_cores():
    out = []
    for src, f, m in (('4x11', 'nonmax/results/cegar_P4B11_state.json', 15),
                      ('5x8', 'nonmax/results/cegar_B8_state.json', 13)):
        cores = json.load(open(f'{ROOT}/{f}'))['cores']
        for k, c in enumerate(cores):
            out.append({'source': src, 'index': k, 'm': m, 'edges': [[tuple(a), tuple(b)] for a, b in c]})
    return out


def haar(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / np.abs(np.diag(R)))


class Core:
    def __init__(self, edges, m):
        sets = sorted({a[0] for e in edges for a in e})
        self.smap = {x: k for k, x in enumerate(sets)}
        self.P = len(sets)
        self.h = 1.0 / (2 * m)
        self.ex = np.array([self.smap[a[0]] for a, b in edges])
        self.ei = np.array([a[1] for a, b in edges])
        self.ey = np.array([self.smap[b[0]] for a, b in edges])
        self.ej = np.array([b[1] for a, b in edges])
        self.ne = len(edges)
        assert np.all(self.ex != self.ey), 'same-setting edge'

    # ---- state chart ----
    def state(self, c, w):
        h = self.h
        s3 = h + c * (1 - h)
        if s3 >= 0.5:
            L, dL = s3, (1 - h)
        else:
            L, dL = 1 - s3, -(1 - h)
        s2 = L + w * (1 - L)
        ds2 = np.array([dL * (1 - w), 1 - L])
        ds3 = np.array([1 - h, 0.0])
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.zeros((2, 3))
        dg[:, 1] = 2 * s2 * ds2
        dg[:, 2] = 2 * s3 * ds3
        return s2, s3, g, dg

    def unitaries(self, p, W):
        A = np.einsum('xk,kab->xab', p.reshape(self.P, 9), EB)
        I = np.eye(3)
        Minv = np.linalg.inv(I + A)                       # (P,3,3)
        C = 2 * Minv - I
        U = W @ C
        # dU/dp_k = -2 W Minv E_k Minv
        dU = -2 * np.einsum('xab,xbc,kcd,xde->xkae', W, Minv, EB, Minv)
        return U, dU

    def resid_parts(self, z, W, fixed_state=None):
        P = self.P
        p = z[:9 * P]
        if fixed_state is None:
            c, w = z[9 * P], z[9 * P + 1]
            s2, s3, g, dg = self.state(c, w)
        else:
            g = fixed_state
            dg = None
        U, dU = self.unitaries(p, W)
        A = U[self.ex, :, self.ei]       # (ne,3) phi_u
        B = U[self.ey, :, self.ej]       # (ne,3) phi_v
        r = np.einsum('ek,k,ek->e', A.conj(), g, B)
        return r, U, dU, A, B, g, dg

    def fun(self, z, W, fixed_state=None):
        r = self.resid_parts(z, W, fixed_state)[0]
        return np.concatenate([r.real, r.imag])

    def jac(self, z, W, fixed_state=None):
        P = self.P
        r, U, dU, A, B, g, dg = self.resid_parts(z, W, fixed_state)
        nz = 9 * P + (0 if fixed_state is not None else 2)
        Jc = np.zeros((self.ne, nz), complex)
        dA = dU[self.ex, :, :, self.ei]  # (ne,9,3)
        dB = dU[self.ey, :, :, self.ej]
        tA = np.einsum('ekl,l,el->ek', dA.conj(), g, B)
        tB = np.einsum('el,l,ekl->ek', A.conj(), g, dB)
        for e in range(self.ne):
            Jc[e, 9 * self.ex[e]:9 * self.ex[e] + 9] += tA[e]
            Jc[e, 9 * self.ey[e]:9 * self.ey[e] + 9] += tB[e]
        if fixed_state is None:
            Jc[:, 9 * P:9 * P + 2] = np.einsum('el,sl,el->es', A.conj(), dg, B)
        return np.vstack([Jc.real, Jc.imag])

    def cost_at(self, z, W, fixed_state=None):
        r = self.resid_parts(z, W, fixed_state)[0]
        return float(np.sum(np.abs(r) ** 2))

    def solve(self, seed, max_nfev=1500, method='trf', state0=None):
        rng = np.random.default_rng(seed)
        W = np.array([haar(rng) for _ in range(self.P)])
        p0 = rng.normal(scale=0.05, size=9 * self.P)
        if state0 is None:
            st = rng.uniform(0, 1, size=2)
            if rng.uniform() < 0.3:
                st[0] = 0.0          # start on the 2m edge
        else:
            st = np.array(state0, float)
        z0 = np.concatenate([p0, st])
        lb = np.concatenate([np.full(9 * self.P, -np.inf), [0.0, 0.0]])
        ub = np.concatenate([np.full(9 * self.P, np.inf), [1.0, 1.0]])
        res = least_squares(self.fun, z0, jac=self.jac, args=(W,), method=method, bounds=(lb, ub),
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        z = res.x
        return self.cost_at(z, W), z, W, res.nfev

    def solve_fixed(self, g, seed, max_nfev=3000, W=None, p0=None):
        rng = np.random.default_rng(seed)
        if W is None:
            W = np.array([haar(rng) for _ in range(self.P)])
        if p0 is None:
            p0 = rng.normal(scale=0.05, size=9 * self.P)
        res = least_squares(self.fun, p0, jac=self.jac, args=(W, g), method='trf',
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        return self.cost_at(res.x, W, g), res.x, W

    def describe(self, z, W):
        P = self.P
        s2, s3, g, _ = self.state(z[9 * P], z[9 * P + 1])
        U, _ = self.unitaries(z[:9 * P], W)
        unit_def = max(float(np.max(np.abs(U[x].conj().T @ U[x] - np.eye(3)))) for x in range(P))
        return {'s2': float(s2), 's3': float(s3), 'c': float(z[9 * P]), 'w': float(z[9 * P + 1]),
                'tri_slack': float(s2 + s3 - 1), 'on_2m_edge': bool(z[9 * P] < 1e-9),
                'unitarity_defect': unit_def}


def selftest():
    """Finite-difference Jacobian check and a realizable sanity graph."""
    rng = np.random.default_rng(1)
    edges = [[(0, 0), (1, 1)], [(0, 1), (2, 2)], [(1, 0), (2, 0)], [(0, 2), (1, 2)]]
    co = Core(edges, 13)
    W = np.array([haar(rng) for _ in range(co.P)])
    z = np.concatenate([rng.normal(size=9 * co.P) * 0.3, [0.37, 0.61]])
    J = co.jac(z, W)
    Jn = np.zeros_like(J)
    for k in range(len(z)):
        d = np.zeros_like(z)
        d[k] = 1e-7
        Jn[:, k] = (co.fun(z + d, W) - co.fun(z - d, W)) / 2e-7
    print('jac fd err', np.max(np.abs(J - Jn)))
    U, _ = co.unitaries(z[:9 * co.P], W)
    print('unitarity', max(np.max(np.abs(u.conj().T @ u - np.eye(3))) for u in U))
    best = min(co.solve(s)[0] for s in range(8))
    print('realizable sanity graph best', best)


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'selftest':
        t = time.time()
        selftest()
        print('time', time.time() - t)
