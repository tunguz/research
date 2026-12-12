#!/usr/bin/env python3
"""Independent re-implementation (verifier F1-2) of the steered-basis model for the
seven-basis Fourier configuration: standard basis + diag(1,1,zeta^b) F, b=0..5.

Built from the formula ray(x=b+1, o) = (1, w^o, z^b w^{2o})/sqrt3 (w=e^{2pi i/3},
z=e^{i pi/3}), ray(0,o) = e_o; word index = lexicographic itertools.product order.
Generators: special lines (common perpendicular of >=2 non-parallel rays, any
settings) and planes a-perp.  Pair (in)compatibility at G is decided by a DUAL
separation SOCP (cvxpy + Clarabel or SCS) and every infeasibility claim is then
re-checked by plain numpy arithmetic on the separating Hermitian matrix Z (shifted
by t*I to absorb any constraint violation), so the verdict does not trust the solver.
"""
import itertools
import numpy as np

W3 = np.exp(2j * np.pi / 3)
Z6 = np.exp(1j * np.pi / 3)
TOL = 1e-9


def build_rays():
    rays = [[np.eye(3, dtype=complex)[o] for o in range(3)]]
    for b in range(6):
        rays.append([np.array([1, W3 ** o, Z6 ** b * W3 ** (2 * o)]) / np.sqrt(3) for o in range(3)])
    return rays


class Model:
    def __init__(self):
        self.rays = build_rays()
        self.R = [self.rays[x][o] for x in range(7) for o in range(3)]     # slot s = 3x+o
        self.words = np.array(list(itertools.product(range(3), repeat=7)), dtype=np.int64)
        self.NW = len(self.words)
        # word x slot membership
        M = np.zeros((self.NW, 21), dtype=bool)
        for x in range(7):
            M[np.arange(self.NW), 3 * x + self.words[:, x]] = True
        self.M = M
        # special lines
        cands = []
        for s, t in itertools.combinations(range(21), 2):
            a, b = self.R[s], self.R[t]
            if abs(abs(np.vdot(a, b)) - 1) < 1e-9:
                continue
            v = np.conj(np.cross(a, b))
            v = v / np.linalg.norm(v)
            cands.append(v)
        lines = []
        for v in cands:
            if not any(abs(abs(np.vdot(u, v)) - 1) < 1e-9 for u in lines):
                lines.append(v)
        self.lines = lines
        self.inc = [np.array([abs(np.vdot(v, a)) < 1e-9 for a in self.R]) for v in lines]
        self.hit = np.array([M[:, inc].any(axis=1) for inc in self.inc])      # nl x NW
        # planes
        self.U = []
        for a in self.R:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(a.conj() @ U, 0, atol=1e-12)
            assert np.allclose(U.conj().T @ U, np.eye(2), atol=1e-12)
            self.U.append(U)
        # Hermitian orthonormal basis (Frobenius)
        B = []
        for i in range(3):
            E = np.zeros((3, 3), complex); E[i, i] = 1; B.append(E)
        for i, j in itertools.combinations(range(3), 2):
            E = np.zeros((3, 3), complex); E[i, j] = E[j, i] = 1 / np.sqrt(2); B.append(E)
        for i, j in itertools.combinations(range(3), 2):
            E = np.zeros((3, 3), complex); E[i, j] = 1j / np.sqrt(2); E[j, i] = -1j / np.sqrt(2); B.append(E)
        self.B = B
        self.Aline = np.array([[np.real(v.conj() @ Bk @ v) for Bk in B] for v in lines])   # nl x 9
        # plane blocks: p, r, Re q, Im q coefficient rows
        self.Pp, self.Pr, self.Pqr, self.Pqi = [], [], [], []
        for U in self.U:
            blocks = [U.conj().T @ Bk @ U for Bk in B]
            self.Pp.append([np.real(b[0, 0]) for b in blocks])
            self.Pr.append([np.real(b[1, 1]) for b in blocks])
            self.Pqr.append([np.real(b[0, 1]) for b in blocks])
            self.Pqi.append([np.imag(b[0, 1]) for b in blocks])
        self.Pp, self.Pr, self.Pqr, self.Pqi = map(np.array, (self.Pp, self.Pr, self.Pqr, self.Pqi))
        self._prob = None

    # ------------------------------------------------------------------
    def Zmat(self, z):
        return sum(zk * Bk for zk, Bk in zip(z, self.B))

    def elig_pair(self, i, j):
        lines = np.nonzero(self.hit[:, i] & self.hit[:, j])[0]
        slots = np.nonzero(self.M[i] & self.M[j])[0]
        return lines, slots

    def elig_set(self, idx):
        idx = list(idx)
        lines = np.nonzero(self.hit[:, idx].all(axis=1))[0]
        slots = np.nonzero(self.M[idx].all(axis=0))[0]
        return lines, slots

    def _build(self, solver):
        import cvxpy as cp
        nl = len(self.lines)
        z = cp.Variable(9)
        c = cp.Parameter(9)
        el = cp.Parameter(nl)        # 1 = eligible line
        es = cp.Parameter(21)        # 1 = eligible plane
        cons = [cp.norm(z, 2) <= 1]
        cons.append(self.Aline @ z + (1 - el) >= 0)
        for s in range(21):
            p = self.Pp[s] @ z
            r = self.Pr[s] @ z
            qr = self.Pqr[s] @ z
            qi = self.Pqi[s] @ z
            d = 1 - es[s]
            cons.append(cp.SOC(p + r + 2 * d, cp.hstack([p - r, 2 * qr, 2 * qi])))
        prob = cp.Problem(cp.Minimize(c @ z), cons)
        self._prob = (prob, z, c, el, es, solver)

    def separate(self, G, lines, slots, solver='CLARABEL'):
        """min <Z,G> over ||Z||_F<=1, Z>=0 on eligible generators.  Returns (val, z)."""
        if self._prob is None or self._prob[5] != solver:
            self._build(solver)
        prob, z, c, el, es, _ = self._prob
        c.value = np.array([np.real(np.trace(Bk @ G)) for Bk in self.B])
        e1 = np.zeros(len(self.lines)); e1[lines] = 1
        e2 = np.zeros(21); e2[slots] = 1
        el.value = e1; es.value = e2
        try:
            prob.solve(solver=solver)
        except Exception:
            # conservative fallback: a failed solve is never counted as a certificate
            try:
                prob.solve(solver='SCS')
            except Exception:
                return None, None
        return prob.value, z.value

    def certify_infeasible(self, G, lines, slots, z):
        """Plain-numpy check of a separating Z.  Returns certified margin (negative =
        certified infeasible: <Z',G> < 0 with Z' = Z + tI satisfying all constraints)."""
        if z is None:
            return None
        Z = self.Zmat(z)
        Z = (Z + Z.conj().T) / 2
        viol = 0.0
        for g in lines:
            v = self.lines[g]
            viol = max(viol, -np.real(v.conj() @ Z @ v))
        for s in slots:
            U = self.U[s]
            ev = np.linalg.eigvalsh(U.conj().T @ Z @ U)
            viol = max(viol, -ev[0])
        val = np.real(np.trace(Z @ G)) + viol * np.real(np.trace(G))
        return val

    def pair_incompatible(self, G, i, j, solver='CLARABEL', thr=-1e-7):
        lines, slots = self.elig_pair(i, j)
        val, z = self.separate(G, lines, slots, solver)
        cert = self.certify_infeasible(G, lines, slots, z)
        return (cert is not None and cert < thr), val, cert

    def set_feasible_primal(self, G, idx):
        """Primal check: find lambda>=0, Q_s PSD with G = sum lam v v^+ + sum U Q U^+ ;
        returns residual (Frobenius) of best fit (cvxpy + SCS-free LS via Clarabel)."""
        import cvxpy as cp
        lines, slots = self.elig_set(idx)
        lam = cp.Variable(len(lines), nonneg=True)
        Qs = [cp.Variable((2, 2), hermitian=True) for _ in slots]
        expr = 0
        for k, g in enumerate(lines):
            v = self.lines[g]
            expr = expr + lam[k] * np.outer(v, v.conj())
        for Q, s in zip(Qs, slots):
            U = self.U[s]
            expr = expr + U @ Q @ U.conj().T
        cons = [Q >> 0 for Q in Qs]
        if isinstance(expr, int):
            return np.linalg.norm(G)
        prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), cons)
        prob.solve(solver='CLARABEL')
        return prob.value


def G_from_json(Gl):
    return np.array([[complex(a, b) for a, b in row] for row in Gl])
