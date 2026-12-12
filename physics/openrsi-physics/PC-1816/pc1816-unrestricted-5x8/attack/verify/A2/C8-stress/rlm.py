#!/usr/bin/env python3
"""Independent stress optimizer for steered-basis G-adjacency cores (verification of claim C8).

Different from region_real.py: Alice bases are EXACT unitaries at all times (Riemannian
Levenberg-Marquardt on U(3)^P with retraction U <- U expm(iH)), so the residual consists
only of the G-adjacency equations phi_a^* G phi_b = 0 (real and imaginary parts).  For exact
unitaries this equals region_real.Problem.cost (its 'I' rows vanish), so values are directly
comparable with the track's numbers; candidates are also re-scored with region_real itself.

State: G = diag(1, s2^2, s3^2); either fixed, or free on the admissible region through
region_real.Region (closed mode, imported read-only).
"""
import json
import os
import sys

import numpy as np

CORES_DIR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores'
sys.path.insert(0, CORES_DIR)
import region_real as RR  # noqa: E402

B8_STATE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax/results/cegar_B8_state.json'

# Hermitian basis (9 real parameters per setting)
HB = []
for k in range(3):
    M = np.zeros((3, 3), complex)
    M[k, k] = 1
    HB.append(M)
for k in range(3):
    for l in range(k + 1, 3):
        M = np.zeros((3, 3), complex)
        M[k, l] = M[l, k] = 1
        HB.append(M)
        M = np.zeros((3, 3), complex)
        M[k, l] = 1j
        M[l, k] = -1j
        HB.append(M)
HB = np.array(HB)  # (9,3,3)


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def load_core(k):
    cores = json.load(open(B8_STATE))['cores']
    return compress([tuple(map(tuple, e)) for e in cores[k]])


def expm_iH(H):
    w, V = np.linalg.eigh(H)
    return (V * np.exp(1j * w)) @ V.conj().T


def rand_unitary(rng):
    Q, R = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    return Q * (np.diag(R) / np.abs(np.diag(R)))


class Core:
    def __init__(self, P, edges, m=13, fixed_s=None):
        self.P = P
        self.edges = edges
        self.x = np.array([e[0][0] for e in edges])
        self.i = np.array([e[0][1] for e in edges])
        self.y = np.array([e[1][0] for e in edges])
        self.j = np.array([e[1][1] for e in edges])
        self.E = len(edges)
        self.region = RR.Region(m, 'closed')
        self.fixed = fixed_s is not None
        if self.fixed:
            self.g_fixed = np.array([1.0, fixed_s[0] ** 2, fixed_s[1] ** 2])

    def state(self, t):
        if self.fixed:
            return self.g_fixed, np.zeros((2, 3))
        return self.region.state(t)

    def resid(self, U, t):
        g, _ = self.state(t)
        A = U[self.x, :, self.i]          # phi_a (E,3)
        Bv = U[self.y, :, self.j]         # phi_b
        r = np.einsum('ek,k,ek->e', A.conj(), g, Bv)
        return np.concatenate([r.real, r.imag])

    def cost(self, U, t):
        return float(np.sum(self.resid(U, t) ** 2))

    def jac(self, U, t):
        g, dg = self.state(t)
        E, P = self.E, self.P
        A = U[self.x, :, self.i]
        Bv = U[self.y, :, self.j]
        # w_b = U_x^* G phi_b ; v_a = U_y^* G phi_a
        w = np.einsum('ekl,k,ek->el', U[self.x].conj(), g, Bv)   # (E,3): sum_k conj(U_x[k,l]) g_k phi_b[k]
        v = np.einsum('ekl,k,ek->el', U[self.y].conj(), g, A)
        # d r_e / d p (setting x): -i (B_p w)[i] ; (setting y): i (v^* B_p)[j]
        d1 = -1j * np.einsum('pil,el->epi', HB, w)[np.arange(E), :, self.i]        # (E,9)
        d2 = 1j * np.einsum('el,plj->epj', v.conj(), HB)[np.arange(E), :, self.j]  # (E,9)
        nst = 0 if self.fixed else 2
        Jc = np.zeros((E, 9 * P + nst), complex)
        for e in range(E):
            Jc[e, 9 * self.x[e]:9 * self.x[e] + 9] += d1[e]
            Jc[e, 9 * self.y[e]:9 * self.y[e] + 9] += d2[e]
        if not self.fixed:
            prod = A.conj() * Bv          # (E,3)
            Jc[:, 9 * P:] = prod @ dg.T
        return np.vstack([Jc.real, Jc.imag])

    def step(self, U, t, d):
        U2 = U.copy()
        for x in range(self.P):
            H = np.tensordot(d[9 * x:9 * x + 9], HB, axes=1)
            U2[x] = U[x] @ expm_iH(H)
        t2 = t if self.fixed else t + d[9 * self.P:]
        return U2, t2

    def lm(self, U, t, iters=3000, lam=1e-2, tol=1e-34, hist_every=0):
        """Levenberg steps from the SVD of J (robust for the underdetermined, rank-deficient system)."""
        r = self.resid(U, t)
        c = float(r @ r)
        hist = []
        it = 0
        for it in range(iters):
            J = self.jac(U, t)
            Uj, S, Vt = np.linalg.svd(J, full_matrices=False)
            beta = Uj.T @ r
            accepted = False
            for _ in range(40):
                d = -Vt.T @ (S * beta / (S ** 2 + lam))
                U2, t2 = self.step(U, t, d)
                r2 = self.resid(U2, t2)
                c2 = float(r2 @ r2)
                if c2 < c:
                    U, t, r, c = U2, t2, r2, c2
                    lam = max(lam / 5, 1e-30)
                    accepted = True
                    break
                lam *= 3
            if hist_every and it % hist_every == 0:
                hist.append((it, c))
            if not accepted or c < tol:
                break
        if hist_every:
            return U, t, c, it, hist
        return U, t, c, it

    def random_start(self, rng):
        U = np.array([rand_unitary(rng) for _ in range(self.P)])
        t = np.zeros(2) if self.fixed else self.region.random_t(rng)
        return U, t

    def rr_cost(self, U, t, m=13):
        """Re-score with the track's region_real.Problem (closed mode) at the same point."""
        pb = RR.Problem(self.P, self.edges, m, 'closed')
        nv = pb.nvec
        V = np.concatenate([U[x].T for x in range(self.P)])   # rows = phi vectors
        if self.fixed:
            s2, s3 = np.sqrt(self.g_fixed[1]), np.sqrt(self.g_fixed[2])
            return None, s2, s3
        z = np.concatenate([V.real.ravel(), V.imag.ravel(), t])
        return pb.cost(z), pb.state_info(z)


def info(core, t):
    if core.fixed:
        return {'s': [1.0, float(np.sqrt(core.g_fixed[1])), float(np.sqrt(core.g_fixed[2]))]}
    d = core.region.info(t)
    return {'s': d['amplitudes_s1_1'], 'active': d['active'], 'triangle_slack': d['triangle_slack'],
            'bound_slack_2m': d['bound_slack_2m']}


def min_ray_distance(U):
    P = U.shape[0]
    dmin = 2.0
    for x in range(P):
        for y in range(x + 1, P):
            ov = np.abs(U[x].conj().T @ U[y]) ** 2
            dmin = min(dmin, float(np.min(1 - ov)))
    return dmin
