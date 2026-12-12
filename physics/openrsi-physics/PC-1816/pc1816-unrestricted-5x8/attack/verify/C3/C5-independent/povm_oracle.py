"""Excludability oracle at G = I (all real POVMs; complex adds nothing for a
real configuration).  Elements: special lines (rank-one L L^T) and Alice planes
a^perp (any PSD supported on a^perp).  A word set T is excludable iff
I in cone(eligible elements of T).
 - numerical decision + certificate: margin SDP (cvxpy/Clarabel, parametrized);
 - exact infeasibility: rational K with L^T K L >= 0, K|a^perp PSD, tr K < 0;
 - exact feasibility: rational decomposition I = sum c_d d d^T over lines and
   integer directions inside eligible planes (HiGHS simplex + Fraction solve)."""
import itertools
from fractions import Fraction as Fr
import numpy as np
import cvxpy as cp
from scipy.optimize import linprog
import c5lib as L

class Oracle:
    def __init__(self, cfg):
        self.cfg = cfg
        self.nl = len(cfg.lines)
        self.np_ = len(cfg.planes)
        self.H = list(cfg.Hl) + list(cfg.Hp)     # element -> allowed-word mask
        self.ne = len(self.H)
        # word -> eligible element mask
        self.Ew = []
        for w in range(cfg.nw):
            e = 0
            for k, h in enumerate(self.H):
                if (h >> w) & 1:
                    e |= 1 << k
            self.Ew.append(e)
        self.ALL = (1 << self.ne) - 1
        self.cache = {}
        self._build()
        self.certs = []   # exact rational K matrices found so far

    def E_of(self, T):
        e = self.ALL
        w = 0
        while T:
            if T & 1:
                e &= self.Ew[w]
            T >>= 1
            w += 1
        return e

    def closure(self, E):
        m = self.cfg.FULL
        for k in range(self.ne):
            if (E >> k) & 1:
                m &= self.H[k]
        return m

    def _build(self):
        cfg = self.cfg
        self.K = cp.Variable((3, 3), symmetric=True)
        self.d = cp.Variable()
        self.s = cp.Parameter(self.ne, nonneg=True)
        cons = [cp.trace(self.K) <= -self.d, cp.abs(self.K) <= 1]
        for k, Lv in enumerate(cfg.lines):
            n = np.array(Lv, float); n /= np.linalg.norm(n)
            cons.append(n @ self.K @ n + 10 * (1 - self.s[k]) >= self.d)
        for j, (x, i, a, u, v) in enumerate(cfg.planes):
            V = np.array([u, v], float).T
            Q, _ = np.linalg.qr(V)
            M = Q.T @ self.K @ Q
            M = (M + M.T) / 2
            cons.append(M + 10 * (1 - self.s[self.nl + j]) * np.eye(2) - self.d * np.eye(2) >> 0)
        self.prob = cp.Problem(cp.Maximize(self.d), cons)

    def margin(self, E):
        self.s.value = np.array([(E >> k) & 1 for k in range(self.ne)], float)
        self.prob.solve(solver=cp.CLARABEL)
        return self.d.value, self.K.value

    def feasible(self, E, tol=1e-6):
        """numerical: True if I in cone(E)."""
        if E in self.cache:
            return self.cache[E]
        # quick exact check with known certificates
        for Kq in self.certs:
            if self.cert_ok(Kq, E):
                self.cache[E] = False
                return False
        d, K = self.margin(E)
        if self.prob.status not in ('optimal', 'optimal_inaccurate') or d is None:
            print('SDP status', self.prob.status, flush=True)
            self.cache[E] = None
            return None
        ans = not (d > tol)
        if not ans:
            Kq = self.round_cert(K, E)
            if Kq is None:
                ans = None  # undecided: numerically infeasible but no exact cert
            else:
                self.certs.append(Kq)
        self.cache[E] = ans
        return ans

    # ---- exact certificate handling
    def round_cert(self, K, E):
        for den in (10**3, 10**4, 10**6):
            Kq = [[Fr(round(K[i][j] * den), den) for j in range(3)] for i in range(3)]
            for i in range(3):
                for j in range(i):
                    Kq[i][j] = Kq[j][i]
            if self.cert_ok(Kq, E):
                return Kq
        return None

    def cert_ok(self, Kq, E):
        """exact: Kq certifies that I is not in cone(E)."""
        if Kq[0][0] + Kq[1][1] + Kq[2][2] >= 0:
            return False
        def qf(a, b):
            return sum(a[i] * Kq[i][j] * b[j] for i in range(3) for j in range(3))
        for k, Lv in enumerate(self.cfg.lines):
            if (E >> k) & 1 and qf(Lv, Lv) < 0:
                return False
        for j, (x, i, a, u, v) in enumerate(self.cfg.planes):
            if (E >> (self.nl + j)) & 1:
                p, q, r = qf(u, u), qf(u, v), qf(v, v)
                if p < 0 or r < 0 or p * r - q * q < 0:
                    return False
        return True

    # ---- exact feasibility (decomposition)
    def exact_decomp(self, E, maxc=4):
        cfg = self.cfg
        dirs = []
        for k, Lv in enumerate(cfg.lines):
            if (E >> k) & 1:
                dirs.append(tuple(Lv))
        for j, (x, i, a, u, v) in enumerate(cfg.planes):
            if (E >> (self.nl + j)) & 1:
                for p in range(-maxc, maxc + 1):
                    for q in range(0, maxc + 1):
                        if q == 0 and p <= 0:
                            continue
                        import math
                        if math.gcd(abs(p), q) != 1:
                            continue
                        dvec = tuple(p * u[t] + q * v[t] for t in range(3))
                        dirs.append(L.prim(dvec))
        dirs = list(dict.fromkeys(dirs))
        if not dirs:
            return None
        idx = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
        A = np.array([[dv[i] * dv[j] for dv in dirs] for (i, j) in idx], float)
        b = np.array([1, 1, 1, 0, 0, 0], float)
        r = linprog(np.zeros(len(dirs)), A_eq=A, b_eq=b, bounds=(0, None), method='highs-ds')
        if r.status != 0:
            return None
        sup = [k for k in range(len(dirs)) if r.x[k] > 1e-12]
        # exact solve on the support
        sol = exact_solve([[Fr(dirs[k][i] * dirs[k][j]) for k in sup] for (i, j) in idx], [Fr(1), Fr(1), Fr(1), 0, 0, 0])
        if sol is None or any(c < 0 for c in sol):
            return None
        S = [[sum(sol[t] * dirs[sup[t]][i] * dirs[sup[t]][j] for t in range(len(sup))) for j in range(3)] for i in range(3)]
        assert S == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        return [(dirs[sup[t]], sol[t]) for t in range(len(sup)) if sol[t] != 0]

def exact_solve(A, b):
    """Solve A c = b exactly (A: rows x cols, Fractions); unique solution needed
    on the given support (else pick a basic solution); None if inconsistent."""
    rows = len(A); cols = len(A[0]) if rows else 0
    M = [list(map(Fr, A[i])) + [Fr(b[i])] for i in range(rows)]
    piv = []
    r = 0
    for c in range(cols):
        p = None
        for i in range(r, rows):
            if M[i][c] != 0:
                p = i; break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == rows:
            break
    for i in range(r, rows):
        if M[i][cols] != 0:
            return None
    sol = [Fr(0)] * cols
    for i, c in enumerate(piv):
        sol[c] = M[i][cols]
    # check
    for i in range(rows):
        if sum(A[i][k] * sol[k] for k in range(cols)) != b[i]:
            return None
    return sol
