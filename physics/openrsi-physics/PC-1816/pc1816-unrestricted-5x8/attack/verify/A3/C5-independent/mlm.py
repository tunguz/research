#!/usr/bin/env python3
"""Independent minimizer for G-adjacency cores on the admissible Schmidt region (claim C5 check).

Formulation (written independently of region_real.py / real3.py):
  * each Alice setting x is an EXACTLY unitary 3x3 matrix U_x (columns phi_{x,i}); steps are
    U_x <- U_x expm(A), A anti-Hermitian with zero diagonal (6 real parameters per setting;
    column phases are gauge), computed by eigh, so unitarity holds to machine precision;
  * objective f = sum over core edges ((x,i),(y,j)) of |phi_{x,i}^* G phi_{y,j}|^2,
    G = diag(1, s2^2, s3^2)  (s1 = 1);  no orthonormality residuals (they vanish exactly);
  * state (s2, s3) in the CLOSED region  s3 >= c = 1/(2m),  s2 + s3 >= 1,  s3 <= s2 <= 1,
    parametrized by a box (p, w) in [c, 1] x [0, 1]:  s3 = p,  s2 = L(p) + w (1 - L(p)),
    L(p) = max(1 - p, p);  bounds handled by a projected Levenberg-Marquardt step with a
    binding set (variables at a bound whose gradient points outward are frozen), then clipped.
Different solver (own LM, exact-unitary manifold, box projection), different seeds.
"""
import math
import time

import numpy as np


def _ah_basis():
    Es = []
    for k in range(3):
        for l in range(k + 1, 3):
            E = np.zeros((3, 3), complex)
            E[k, l], E[l, k] = 1, -1
            Es.append(E)
            E = np.zeros((3, 3), complex)
            E[k, l], E[l, k] = 1j, 1j
            Es.append(E)
    return np.array(Es)


EB = _ah_basis()


def box_state(p, w):
    if p <= 0.5:
        L, dL = 1.0 - p, -1.0
    else:
        L, dL = p, 1.0
    s2 = L + w * (1.0 - L)
    return s2, p, dL * (1.0 - w), 1.0 - L


def haar(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    return Q * (d / np.abs(d))


class Core:
    def __init__(self, edges, P, m=13):
        self.P = P
        self.m = m
        self.c = 1.0 / (2 * m)
        e = np.array([[x, i, y, j] for (x, i), (y, j) in edges], int)
        self.ex, self.ei, self.ey, self.ej = e.T
        self.E = len(edges)
        self.n = 6 * P + 2
        self.rows = np.arange(self.E)

    def residual(self, U, p, w):
        s2, s3, _, _ = box_state(p, w)
        g = np.array([1.0, s2 * s2, s3 * s3])
        A = U[self.ex, :, self.ei]
        B = U[self.ey, :, self.ej]
        return np.sum(A.conj() * g * B, axis=1), A, B, g, s2, s3

    def cost(self, U, p, w):
        r = self.residual(U, p, w)[0]
        return float(np.sum(r.real ** 2 + r.imag ** 2))

    def rj(self, U, p, w):
        r, A, B, g, s2, s3 = self.residual(U, p, w)
        _, _, ds2p, ds2w = box_state(p, w)
        dU = np.einsum('xab,pbc->xpac', U, EB)
        dA = dU[self.ex, :, :, self.ei]
        dB = dU[self.ey, :, :, self.ej]
        ra = np.einsum('epk,k,ek->ep', dA.conj(), g, B)
        rb = np.einsum('ek,k,epk->ep', A.conj(), g, dB)
        Jc = np.zeros((self.E, self.n), complex)
        for q in range(6):
            Jc[self.rows, 6 * self.ex + q] += ra[:, q]
            Jc[self.rows, 6 * self.ey + q] += rb[:, q]
        d2 = A[:, 1].conj() * (2 * s2) * B[:, 1]
        d3 = A[:, 2].conj() * (2 * s3) * B[:, 2]
        Jc[:, 6 * self.P] = d2 * ds2p + d3
        Jc[:, 6 * self.P + 1] = d2 * ds2w
        return np.concatenate([r.real, r.imag]), np.vstack([Jc.real, Jc.imag])

    def retract(self, U, d):
        A = np.einsum('xq,qab->xab', d.reshape(self.P, 6), EB)
        wv, V = np.linalg.eigh(-1j * A)
        X = np.einsum('xab,xb,xcb->xac', V, np.exp(1j * wv), V.conj())
        return np.einsum('xab,xbc->xac', U, X)

    def solve(self, U, p, w, iters=1500, tol=1e-32, stall=150, fix_state=False):
        c = self.c
        ip, iw = 6 * self.P, 6 * self.P + 1
        R, J = self.rj(U, p, w)
        f = float(R @ R)
        lam = 1e-3
        hist = [f]
        for it in range(iters):
            if f < tol:
                break
            gr = J.T @ R
            H = J.T @ J
            free = np.ones(self.n, bool)
            eps = 1e-15
            if (p - c <= eps and gr[ip] > 0) or (1 - p <= eps and gr[ip] < 0):
                free[ip] = False
            if (w <= eps and gr[iw] > 0) or (1 - w <= eps and gr[iw] < 0):
                free[iw] = False
            if fix_state:
                free[ip] = free[iw] = False
            Hf = H[np.ix_(free, free)]
            gf = gr[free]
            dg = np.diag(Hf)
            D = np.maximum(dg, 1e-9 * max(1.0, dg.max()))
            ok = False
            for _ in range(40):
                try:
                    d = np.linalg.solve(Hf + lam * np.diag(D), -gf)
                except np.linalg.LinAlgError:
                    lam *= 10
                    continue
                delta = np.zeros(self.n)
                delta[free] = d
                U2 = self.retract(U, delta[:6 * self.P])
                p2 = min(max(p + delta[ip], c), 1.0)
                w2 = min(max(w + delta[iw], 0.0), 1.0)
                R2, J2 = self.rj(U2, p2, w2)
                f2 = float(R2 @ R2)
                if f2 < f:
                    U, p, w, R, J, f = U2, p2, w2, R2, J2, f2
                    lam = max(lam / 3.0, 1e-16)
                    ok = True
                    break
                lam *= 4.0
                if lam > 1e20:
                    break
            if not ok:
                break
            hist.append(f)
            if len(hist) > stall and f > hist[-stall - 1] * (1 - 1e-7):
                break
        # re-unitarize (polar) and re-evaluate
        Uo = []
        for x in range(self.P):
            W, _, Vh = np.linalg.svd(U[x])
            Uo.append(W @ Vh)
        U = np.array(Uo)
        return self.cost(U, p, w), U, p, w, it + 1

    def info(self, p, w):
        s2, s3, _, _ = box_state(p, w)
        tri, b2m, e12, e23 = s2 + s3 - 1.0, s3 - self.c, 1.0 - s2, s2 - s3
        act = [n for n, v in (('triangle', tri), ('2m', b2m), ('g1=g2', e12), ('g2=g3', e23)) if v < 1e-6]
        return {'s2': s2, 's3': s3, 'triangle_slack': tri, 'slack_2m': b2m, 'active': act}

    def random_start(self, rng):
        U = np.array([haar(rng) for _ in range(self.P)])
        return U, rng.uniform(self.c, 1.0), rng.uniform(0.0, 1.0)


def multistart(edges, P, seed, budget_s=12.0, max_starts=24, iters=1500, polish_k=2, polish_iters=8000, m=13,
               tol_real=1e-20, interior=1e-8):
    core = Core(edges, P, m)
    rng = np.random.default_rng(seed)
    t0 = time.time()
    runs = []
    realized_inside = None
    ns = 0
    while ns < max_starts and (time.time() - t0 < budget_s or ns < 4):
        U, p, w = core.random_start(rng)
        f, U, p, w, nit = core.solve(U, p, w, iters=iters)
        ns += 1
        runs.append((f, U, p, w))
        inf = core.info(p, w)
        if f < tol_real and inf['triangle_slack'] > interior:
            realized_inside = (f, inf)
            break
    runs.sort(key=lambda r: r[0])
    best = runs[0]
    if realized_inside is None:
        for f0, U, p, w in runs[:polish_k]:
            f, U2, p2, w2, _ = core.solve(U, p, w, iters=polish_iters, stall=600)
            if f < best[0]:
                best = (f, U2, p2, w2)
            inf = core.info(p2, w2)
            if f < tol_real and inf['triangle_slack'] > interior:
                realized_inside = (f, inf)
    f, U, p, w = best
    inf = core.info(p, w)
    costs = sorted(r[0] for r in runs)
    return {'best_f': f, 'info': inf, 'n_starts': ns, 'start_costs_q': [costs[0], costs[len(costs) // 2], costs[-1]],
            'realized_inside': realized_inside is not None,
            'realized_info': None if realized_inside is None else realized_inside[1],
            'U': [[[complex(v).real, complex(v).imag] for v in row] for Ux in U for row in Ux],
            'p': p, 'w': w, 'time_s': time.time() - t0}
