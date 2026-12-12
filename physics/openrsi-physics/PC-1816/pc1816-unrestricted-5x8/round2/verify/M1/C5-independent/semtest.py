#!/usr/bin/env python3
"""Own numerical semantic tester for closure clauses (independent of the track's code).

Realization: K = exp(Hk) (Hermitian positive definite), every setting x a K-orthonormal basis
X_x = K^(-1/2) U_x with U_x = exp(i S_x) unitary (so X_i^* K X_j = delta_ij automatically).
Facts: R(a,b,m): a^* K^m b = 0; P(a,b,k): a parallel to K^k b; E(a): K a parallel to a;
H(a,m,b,c,j): R(a,b,m) and R(a,c,m+j); I(b,c): b^* K^r c = 0 for some integer r.
A clause is FALSIFIED at a realization if every negative literal's fact holds and every positive literal's fact fails.
search(): least squares on the facts that must hold (normalised residuals), random restarts; a witness needs
premise residual < 1e-9 and every positive-literal falsity margin > 1e-4 (cond(K) reported).  NUMERICAL.
"""
import os
import numpy as np
from scipy.optimize import least_squares


def herm(p):
    H = np.empty((3, 3), complex)
    H[0, 0], H[1, 1], H[2, 2] = p[0], p[1], p[2]
    H[0, 1] = p[3] + 1j * p[4]
    H[0, 2] = p[5] + 1j * p[6]
    H[1, 2] = p[7] + 1j * p[8]
    H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
    return H


class Real:
    def __init__(self, settings):
        self.settings = sorted(settings)
        self.n = 9 + 9 * len(self.settings)

    def build(self, th):
        w, Vk = np.linalg.eigh(herm(th[:9]))
        self.w, self.Vk = w, Vk
        Kmh = (Vk * np.exp(-0.5 * w)) @ Vk.conj().T
        self.X = {}
        for t, x in enumerate(self.settings):
            ws, Vs = np.linalg.eigh(herm(th[9 + 9 * t:18 + 9 * t]))
            Ux = (Vs * np.exp(1j * ws)) @ Vs.conj().T
            Xx = Kmh @ Ux
            for i in range(3):
                self.X[(x, i)] = Xx[:, i]

    def Kp(self, t, v):
        return self.Vk @ (np.exp(t * self.w) * (self.Vk.conj().T @ v))

    def cond(self):
        return float(np.exp(self.w.max() - self.w.min()))

    # residual vectors (zero iff the fact holds); all normalised
    def rR(self, a, b, m):
        u = self.X[a]
        v = self.Kp(m, self.X[b])
        z = np.vdot(u, v) / (np.linalg.norm(u) * np.linalg.norm(v))
        return np.array([z.real, z.imag])

    def rpar(self, u, w):
        u = u / np.linalg.norm(u)
        w = w / np.linalg.norm(w)
        r = u - np.vdot(w, u) * w
        return np.concatenate([r.real, r.imag])

    def rP(self, a, b, k):
        return self.rpar(self.X[a], self.Kp(k, self.X[b]))

    def rE(self, a):
        return self.rpar(self.X[a], self.Kp(1, self.X[a]))


def vertices_of(f):
    k = f[0]
    if k in ('R', 'P'):
        return [f[1], f[2]]
    if k == 'E':
        return [f[1]]
    if k == 'I':
        return [f[1], f[2]]
    if k == 'H':
        return [f[1], f[3], f[4]]
    raise ValueError(f)


def true_res(M, f, ichoice):
    """residual of 'fact f holds' (I uses the chosen exponent)."""
    k = f[0]
    if k == 'R':
        return M.rR(f[1], f[2], f[3])
    if k == 'P':
        return M.rP(f[1], f[2], f[3])
    if k == 'E':
        return M.rE(f[1])
    if k == 'H':
        _, a, m, b, c, j = f
        return np.concatenate([M.rR(a, b, m), M.rR(a, c, m + j)])
    if k == 'I':
        return M.rR(f[1], f[2], ichoice[f])
    raise ValueError(f)


def false_margin(M, f):
    """>0 iff fact f fails (I: checked for |r| <= 8 only)."""
    k = f[0]
    if k == 'R':
        return float(np.linalg.norm(M.rR(f[1], f[2], f[3])))
    if k == 'P':
        return float(np.linalg.norm(M.rP(f[1], f[2], f[3])))
    if k == 'E':
        return float(np.linalg.norm(M.rE(f[1])))
    if k == 'H':
        _, a, m, b, c, j = f
        return max(float(np.linalg.norm(M.rR(a, b, m))), float(np.linalg.norm(M.rR(a, c, m + j))))
    if k == 'I':
        return min(float(np.linalg.norm(M.rR(f[1], f[2], r))) for r in range(-8, 9))
    raise ValueError(f)


def search(clause, restarts=12, seed=0, stop_on_witness=True):
    """clause: list of (sign, fact). Returns dict with verdict and best stats."""
    rng = np.random.default_rng(seed)
    facts = [f for _, f in clause]
    settings = {v[0] for f in facts for v in vertices_of(f)}
    M = Real(settings)
    prem = [f for s, f in clause if s < 0]
    concl = [f for s, f in clause if s > 0]
    best_prem = np.inf
    best = None
    sols = []
    for t in range(restarts):
        ich = {f: int(rng.integers(-3, 4)) for f in prem if f[0] == 'I'}
        th0 = rng.normal(size=M.n)
        th0[:9] *= 0.7
        lo = np.full(M.n, -np.inf)
        hi = np.full(M.n, np.inf)
        lo[:9], hi[:9] = -2.0, 2.0
        th0 = np.clip(th0, lo + 1e-6, hi - 1e-6)
        if prem:
            def F(th):
                M.build(th)
                return np.concatenate([true_res(M, f, ich) for f in prem])
            try:
                r = least_squares(F, th0, bounds=(lo, hi), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=int(os.environ.get("C5_NFEV", "300")))
                th = r.x
            except Exception as ex:  # numerical failure counts as no solution
                continue
            M.build(th)
            pr = float(np.max(np.abs(np.concatenate([true_res(M, f, ich) for f in prem]))))
        else:
            th = th0
            M.build(th)
            pr = 0.0
        best_prem = min(best_prem, pr)
        marg = min([false_margin(M, f) for f in concl], default=np.inf)
        rec = {'premise_residual': pr, 'conclusion_margin': marg, 'condK': M.cond(), 'ichoice': {str(k): v for k, v in ich.items()}}
        if pr < 1e-9:
            sols.append(rec)
        if pr < 1e-9 and marg > 1e-4:
            best = rec
            if stop_on_witness:
                break
    if best is not None:
        verdict = 'UNSOUND (numerical witness)'
    elif sols:
        verdict = 'premises satisfiable, conclusion forced at all %d solutions (numerical)' % len(sols)
    else:
        verdict = 'premises never satisfied (min residual %.2e)' % best_prem
    return {'verdict': verdict, 'witness': best, 'n_premise_solutions': len(sols),
            'max_margin_at_solutions': max([s['conclusion_margin'] for s in sols], default=None),
            'min_premise_residual': best_prem}
