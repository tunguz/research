#!/usr/bin/env python3
"""Fast realizability test with an analytic Jacobian.

Unknowns: complex 3x3 matrices M_x (columns = Alice's vectors phi_{x,i}) and
t1, t2 with G = diag(1, e^{s1}, e^{s2}), s = SMAX tanh(t).  Residuals (all
sesquilinear): M_x^* M_x - I, and phi_u^* G phi_v for every edge.  Extra
"line" vectors (Bob vectors that are not steered states) can be added: they
are free unit vectors b with constraints <b, Lambda conj(phi_u)> = 0, which in
these variables reads b^T Lambda conj... ; we keep them in the phi-picture as
c = conj(Lambda b)-type unknowns: a Bob vector beta is orthogonal to the
steered state of phi_u iff phi_u^* Lambda conj(beta) = 0, i.e. phi_u^* L c = 0
with c = conj(beta), L = Lambda = diag(sqrt g).
"""
import numpy as np
from scipy.optimize import least_squares

SMAX = 5.0
TOL = 1e-20


class Problem:
    """pairs: list of (kind, a, b) with kind in {'on', 'G', 'L', 'I'}:
       'on' : orthonormality inside an Alice basis (a=(x,i), b=(x,j)), target delta_ij
       'G'  : phi_a^* G phi_b = 0  (G-adjacency of Alice vectors)
       'L'  : phi_a^* L c_b = 0    (Bob line vector b orthogonal to steered state a)
       'I'  : c_a^* c_b = 0        (two Bob line vectors orthogonal)
       'n'  : c_a^* c_a = 1        (normalisation of a Bob line vector)
    """

    def __init__(self, P, edges, lines=None, line_alice=(), line_line=()):
        self.P = P
        self.nl = len(lines or [])
        self.nvec = 3 * P + self.nl            # vector slots: Alice (x,i) -> 3x+i, lines after
        self.n = 6 * self.nvec + 2
        pairs = []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    pairs.append(('I', 3 * x + i, 3 * x + j, 1.0 if i == j else 0.0))
        for (x, i), (y, j) in edges:
            pairs.append(('G', 3 * x + i, 3 * y + j, 0.0))
        for (x, i), l in line_alice:
            pairs.append(('L', 3 * x + i, 3 * P + l, 0.0))
        for l1, l2 in line_line:
            pairs.append(('I', 3 * P + l1, 3 * P + l2, 0.0))
        for l in range(self.nl):
            pairs.append(('I', 3 * P + l, 3 * P + l, 1.0))
        self.pairs = pairs
        self.m = sum(1 if (a == b) else 2 for _, a, b, _ in pairs)
        self.mpad = max(self.m, self.n)

    def split(self, z):
        V = (z[:3 * self.nvec] + 1j * z[3 * self.nvec:6 * self.nvec]).reshape(self.nvec, 3)
        t = z[6 * self.nvec:6 * self.nvec + 2]
        s = SMAX * np.tanh(t)
        g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
        dg = np.zeros((2, 3))
        dg[0, 1] = g[1] * SMAX * (1 - np.tanh(t[0]) ** 2)
        dg[1, 2] = g[2] * SMAX * (1 - np.tanh(t[1]) ** 2)
        return V, g, dg

    def weights(self, kind, g, dg):
        if kind == 'I':
            return np.ones(3), None
        if kind == 'G':
            return g, dg
        # 'L': sqrt(g)
        L = np.sqrt(g)
        return L, dg / (2 * L)

    def fun(self, z):
        V, g, dg = self.split(z)
        r = np.zeros(self.mpad)
        k = 0
        for kind, a, b, off in self.pairs:
            w, _ = self.weights(kind, g, dg)
            v = np.sum(np.conj(V[a]) * w * V[b]) - off
            if a == b:
                r[k] = v.real; k += 1
            else:
                r[k] = v.real; r[k + 1] = v.imag; k += 2
        return r

    def jac(self, z):
        V, g, dg = self.split(z)
        J = np.zeros((self.mpad, self.n))
        nv = self.nvec
        k = 0
        for kind, a, b, off in self.pairs:
            w, dw = self.weights(kind, g, dg)
            A, B = V[a], V[b]
            # d/dRe A = w B, d/dIm A = -i w B, d/dRe B = w conj(A), d/dIm B = i w conj(A)
            dReA = w * B
            dImA = -1j * w * B
            dReB = w * np.conj(A)
            dImB = 1j * w * np.conj(A)
            rows = [k] if a == b else [k, k + 1]
            for comp, row in zip((np.real, np.imag), rows):
                J[row, 3 * a:3 * a + 3] += comp(dReA)
                J[row, 3 * nv + 3 * a:3 * nv + 3 * a + 3] += comp(dImA)
                J[row, 3 * b:3 * b + 3] += comp(dReB)
                J[row, 3 * nv + 3 * b:3 * nv + 3 * b + 3] += comp(dImB)
                if dw is not None:
                    for l in range(2):
                        J[row, 6 * nv + l] += comp(np.sum(np.conj(A) * dw[l] * B))
            k += len(rows)
        return J

    def start(self, rng):
        z = []
        V = []
        for x in range(self.P):
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            V.extend(Q.T)
        for l in range(self.nl):
            c = rng.normal(size=3) + 1j * rng.normal(size=3)
            V.append(c / np.linalg.norm(c))
        V = np.array(V)
        return np.concatenate([V.real.ravel(), V.imag.ravel(), rng.normal(scale=0.7, size=2)])

    def solve(self, seed, max_nfev=1000):
        rng = np.random.default_rng(seed)
        z0 = self.start(rng)
        res = least_squares(self.fun, z0, jac=self.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                            max_nfev=max_nfev)
        return 2 * res.cost, res.x


def one_start(args):
    P, edges, seed = args[:3]
    extra = args[3] if len(args) > 3 else {}
    pb = Problem(P, edges, **extra)
    try:
        return pb.solve(seed)
    except Exception:
        return np.inf, None


def test(edges, P, pool, starts=32, seed0=0, extra=None):
    edges = [tuple(map(tuple, e)) for e in edges]
    jobs = [(P, edges, seed0 + k, extra or {}) for k in range(starts)]
    best = (np.inf, None)
    for c, z in pool.imap_unordered(one_start, jobs):
        if c < best[0]:
            best = (c, z)
    return best[0] < TOL, best[0], best[1]


def unpack(z, P, nl=0):
    pb = Problem(P, [], lines=[0] * nl)
    V, g, _ = pb.split(z)
    U = np.array([V[3 * x:3 * x + 3].T for x in range(P)])
    return U, g, V[3 * P:]
