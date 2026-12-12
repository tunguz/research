#!/usr/bin/env python3
"""Riemannian Levenberg-Marquardt realizer (verifier A3/C1-stress), independent of region_real.py.

Unknowns: exactly unitary Alice bases U_x (updated multiplicatively, U_x <- U_x cay(K_x), K_x
skew-Hermitian, 9 real parameters) and the state on the OPEN admissible region
    s1 = 1, s3 = c + (1-c) sig(p) (c = 1/2m), s2 = lo + (1-lo) sig(q), lo = max(s3, 1-s3)
(strict triangle condition built in; the closed side s3 = 1/2m only approached).
Residuals: Re/Im of phi_u^* G phi_v over the core edges, G = diag(1, s2^2, s3^2),
phi_{x,i} = column i of U_x.  Hand-written LM with the analytic Lie-algebra Jacobian.
A realization counts if sum |r|^2 < 1e-20 and slack s2 + s3 - 1 > 1e-8 (the track's criteria).
"""
import numpy as np

TOL = 1e-20
INTERIOR = 1e-8

# basis of skew-Hermitian 3x3 matrices
_E = []
for k in range(3):
    M = np.zeros((3, 3), complex)
    M[k, k] = 1j
    _E.append(M)
for k in range(3):
    for l in range(k + 1, 3):
        M = np.zeros((3, 3), complex)
        M[k, l], M[l, k] = 1, -1
        _E.append(M)
        M = np.zeros((3, 3), complex)
        M[k, l], M[l, k] = 1j, 1j
        _E.append(M)
EB = np.array(_E)          # (9, 3, 3)
I3 = np.eye(3)


def sig(t):
    return 0.5 * (1.0 + np.tanh(0.5 * t))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {x: k for k, x in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class RLM:
    def __init__(self, edges, m=13):
        ce, P = compress(edges)
        self.P = P
        self.c = 1.0 / (2 * m)
        self.xa = np.array([u[0] for u, v in ce])
        self.ia = np.array([u[1] for u, v in ce])
        self.xb = np.array([v[0] for u, v in ce])
        self.ib = np.array([v[1] for u, v in ce])
        self.nE = len(ce)
        self.n = 9 * P + 2

    def state(self, t):
        p, q = t
        s3 = self.c + (1 - self.c) * sig(p)
        if s3 >= 0.5:
            lo, dlo = s3, 1.0
        else:
            lo, dlo = 1 - s3, -1.0
        sq = sig(q)
        s2 = lo + (1 - lo) * sq
        ds3_dp = (1 - self.c) * sig(p) * (1 - sig(p))
        ds2_dp = dlo * ds3_dp * (1 - sq)
        ds2_dq = (1 - lo) * sq * (1 - sq)
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.array([[0.0, 2 * s2 * ds2_dp, 2 * s3 * ds3_dp], [0.0, 2 * s2 * ds2_dq, 0.0]])
        return g, dg, s2, s3

    def residual(self, U, t, jac=False):
        g, dg, s2, s3 = self.state(t)
        A = U[self.xa][np.arange(self.nE), :, self.ia]      # phi_u  (nE, 3)
        B = U[self.xb][np.arange(self.nE), :, self.ib]      # phi_v
        val = np.einsum('ek,k,ek->e', A.conj(), g, B)
        r = np.concatenate([val.real, val.imag])
        if not jac:
            return r
        J = np.zeros((2 * self.nE, self.n))
        a = np.einsum('ekm,k,ek->em', U[self.xa].conj(), g, B)      # U_x^* G phi_v
        w = np.einsum('ekm,k,ek->em', U[self.xb].conj(), g, A)      # U_y^* G phi_u
        du = -np.einsum('pem,em->pe', EB[:, self.ia, :], a)          # (9, nE)
        dv = np.einsum('pme,em->pe', EB[:, :, self.ib], w.conj())     # (9, nE)
        rows = np.arange(self.nE)
        for k in range(9):
            np.add.at(J, (rows, 9 * self.xa + k), du[k].real)
            np.add.at(J, (rows + self.nE, 9 * self.xa + k), du[k].imag)
            np.add.at(J, (rows, 9 * self.xb + k), dv[k].real)
            np.add.at(J, (rows + self.nE, 9 * self.xb + k), dv[k].imag)
        for k in range(2):
            dval = np.einsum('ek,k,ek->e', A.conj(), dg[k], B)
            J[:self.nE, 9 * self.P + k] = dval.real
            J[self.nE:, 9 * self.P + k] = dval.imag
        return r, J

    def apply(self, U, t, d):
        K = np.einsum('xp,pij->xij', d[:9 * self.P].reshape(self.P, 9), EB)
        C = np.linalg.solve(I3 - 0.5 * K, I3 + 0.5 * K)             # Cayley: unitary
        return U @ C, t + d[9 * self.P:]

    def solve(self, rng, iters=600, U=None, t=None):
        if U is None:
            U = np.linalg.qr(rng.normal(size=(self.P, 3, 3)) + 1j * rng.normal(size=(self.P, 3, 3)))[0]
        if t is None:
            t = rng.normal(scale=2.5, size=2)
        r, J = self.residual(U, t, True)
        f = r @ r
        lam = 1e-3
        for _ in range(iters):
            if f < 1e-30:
                break
            H = J.T @ J
            gr = J.T @ r
            improved = False
            for _ in range(12):
                try:
                    d = -np.linalg.solve(H + lam * (np.diag(np.diag(H)) + 1e-12 * np.eye(self.n)), gr)
                except np.linalg.LinAlgError:
                    lam *= 10
                    continue
                U2, t2 = self.apply(U, t, d)
                r2 = self.residual(U2, t2)
                f2 = r2 @ r2
                if f2 < f:
                    U, t = U2, t2
                    r, J = self.residual(U, t, True)
                    rel = (f - f2) / max(f, 1e-300)
                    f = f2
                    lam = max(lam / 3, 1e-12)
                    improved = True
                    break
                lam *= 4
            if not improved or (rel < 1e-14 and f < 1e-24):
                break
        g, dg, s2, s3 = self.state(t)
        return float(f), U, t, float(s2), float(s3)


def run_core(edges, m, starts, rng, iters=600):
    pb = RLM(edges, m)
    best = None
    nreal = 0
    first = None
    globals()['_ND'] = 0
    deep = {'1e-6': None, '1e-3': None}     # least res^2 among end points with slack above the level
    for k in range(starts):
        f, U, t, s2, s3 = pb.solve(rng, iters)
        slack = s2 + s3 - 1
        if best is None or f < best[0]:
            best = (f, s2, s3, slack)
        for lv in deep:
            if slack > float(lv) and (deep[lv] is None or f < deep[lv][0]):
                deep[lv] = (f, s2, s3, slack)
        if f < TOL and slack > INTERIOR:
            nreal += 1
            V = np.array([U[x][:, i] for x in range(pb.P) for i in range(3)])
            dmin = min(1 - abs(np.vdot(V[a], V[b])) ** 2 for a in range(len(V)) for b in range(len(V))
                       if a // 3 != b // 3)
            if dmin > 1e-4:
                ndistinct = locals().get('ndistinct', 0) + 1
                globals()['_ND'] = globals().get('_ND', 0) + 1
            if first is None:
                # independent re-evaluation of the residual after re-orthonormalization
                Uo = np.array([W @ Vh for W, _, Vh in (np.linalg.svd(Ux) for Ux in U)])
                f2 = float(np.sum(pb.residual(Uo, t) ** 2))
                first = {'start': k, 'res2': f, 'res2_reorth': f2, 's2': s2, 's3': s3, 'slack': slack,
                         'U_re': Uo.real.tolist(), 'U_im': Uo.imag.tolist()}
    return {'best_res2': best[0], 'best_s2': best[1], 'best_s3': best[2], 'best_slack': best[3],
            'n_realizations': nreal, 'first_realization': first, 'starts': starts, 'P': pb.P,
            'best_with_slack_above': deep, 'n_realizations_distinct_rays': globals().get('_ND', 0)}
