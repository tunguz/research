"""Independent feasibility oracle for  I in C(E)  (G = I), E = set of eligible
generators (lines v, planes a^perp).

Method (different from the track's cvxpy+Clarabel SDP): HiGHS LP on the DUAL
side with cutting planes,
    min Tr H  s.t.  v^dag H v >= 0 (eligible lines),
                   u^dag H u >= 0 (cut vectors u in eligible planes),
                   -1 <= H coordinates <= 1,
adding the most negative eigenvector of every compression U^dag H U as a new cut
until all compressions are PSD.  Since the LP is a relaxation of the true dual,
an LP value >= -1e-9 proves (numerically) that I is in the cone (feasible).  If
the cuts converge with value d < 0, H + (|d|/6) I is a strictly valid dual
certificate; it is rationalised and checked in EXACT integer arithmetic over
Z[sqrt(-3)] against all 126 generators (its exact OK set is cached, and any
later E contained in a cached OK set is certified exactly without a new LP).
"""
import math
import numpy as np
from scipy.optimize import linprog

SQ3 = math.sqrt(3.0)
DEN = 10 ** 9


def hrow(v):
    r = np.zeros(9)
    r[0:3] = np.abs(v) ** 2
    for k, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
        z = np.conj(v[i]) * v[j]
        r[3 + k] = 2 * z.real
        r[6 + k] = -2 * z.imag
    return r


def hmat(h):
    H = np.zeros((3, 3), dtype=complex)
    H[0, 0], H[1, 1], H[2, 2] = h[0], h[1], h[2]
    for k, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
        H[i, j] = h[3 + k] + 1j * h[6 + k]
        H[j, i] = np.conj(H[i, j])
    return H


# ---------------- exact arithmetic in Q(sqrt(-3)) with integers ----------------
# element (x, q) = x + q*s, s = sqrt(-3); Eisenstein a + b z = (2a + b)/2 + (b/2) s,
# so 2*(a + b z) = (2a + b, b) is integral.
def eis2(p):
    a, b = p
    return (2 * a + b, b)


def qm(p, q):
    return (p[0] * q[0] - 3 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def qc(p):
    return (p[0], -p[1])


def qa(p, q):
    return (p[0] + q[0], p[1] + q[1])


def form(Hx, u, w):
    """u^dag H w for integer-coordinate vectors u, w (Q(s) pairs) and exact H."""
    s = (0, 0)
    for i in range(3):
        for j in range(3):
            s = qa(s, qm(qm(qc(u[i]), Hx[i][j]), w[j]))
    return s


class Oracle:
    def __init__(self, geo):
        self.G = geo
        self.rows_line = [hrow(v) for v in geo.flines]
        self.ex_lines = [[eis2(x) for x in v] for v in geo.lines]
        self.ex_planes = [[[eis2(x) for x in u] for u in P] for P in geo.plane_basis]
        self.certs = []      # list of (OKmask, integer H)
        self.cache = {}
        self.stats = {'lp_calls': 0, 'cached_exact': 0, 'new_certs': 0, 'feasible': 0,
                      'undecided': 0, 'maxit_hit': 0, 'cert_exact_fail': 0}

    # ---------- exact certificate ----------
    def exact_H(self, H):
        Hx = [[None] * 3 for _ in range(3)]
        for i in range(3):
            Hx[i][i] = (int(round(H[i, i].real * DEN)), 0)
            for j in range(i + 1, 3):
                x = int(round(H[i, j].real * DEN))
                q = int(round(H[i, j].imag / SQ3 * DEN))
                Hx[i][j] = (x, q)
                Hx[j][i] = (x, -q)
        return Hx

    def ok_mask(self, Hx):
        ok = 0
        G = self.G
        for g in range(G.nl):
            v = self.ex_lines[g]
            val = form(Hx, v, v)
            assert val[1] == 0
            if val[0] >= 0:
                ok |= 1 << g
        for p in range(len(self.ex_planes)):
            u1, u2 = self.ex_planes[p]
            m11 = form(Hx, u1, u1)[0]
            m22 = form(Hx, u2, u2)[0]
            m12 = form(Hx, u1, u2)
            det = m11 * m22 - (m12[0] ** 2 + 3 * m12[1] ** 2)
            if m11 >= 0 and m22 >= 0 and det >= 0:
                ok |= 1 << (G.nl + p)
        return ok

    def exact_infeasible(self, E):
        for ok, Hx in self.certs:
            if E & ~ok == 0:
                return True
        return False

    # ---------- LP with cutting planes ----------
    def lp_decide(self, E, maxit=400, psd_tol=1e-11):
        G = self.G
        Ls = [g for g in range(G.nl) if (E >> g) & 1]
        Ps = [g - G.nl for g in range(G.nl, G.ng) if (E >> g) & 1]
        rows = [self.rows_line[g] for g in Ls]
        r2 = 1 / math.sqrt(2)
        for p in Ps:
            U = G.fplanes[p]
            u1, u2 = U[:, 0], U[:, 1]
            for c in (u1, u2, (u1 + u2) * r2, (u1 - u2) * r2, (u1 + 1j * u2) * r2, (u1 - 1j * u2) * r2):
                rows.append(hrow(c))
        c = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], dtype=float)
        d = None
        h = None
        for it in range(maxit):
            self.stats['lp_calls'] += 1
            if rows:
                res = linprog(c, A_ub=-np.array(rows), b_ub=np.zeros(len(rows)),
                              bounds=[(-1, 1)] * 9, method='highs')
                if res.status != 0:
                    return 'undecided', None, None, it
                h, d = res.x, res.fun
            else:
                h, d = np.array([-1, -1, -1, 0, 0, 0, 0, 0, 0.]), -3.0
            if d > -1e-9:
                self.last_rows = rows
                return 'feasible', d, h, it
            H = hmat(h)
            new = []
            # a cut is needed only where the compression is below d/12: then
            # H + (|d|/6) I has every compression >= |d|/12 > 0 (strict margin)
            thr = min(d / 12.0, -psd_tol)
            for p in Ps:
                U = G.fplanes[p]
                Cm = U.conj().T @ H @ U
                w, Vv = np.linalg.eigh(Cm)
                if w[0] < thr:
                    new.append(hrow(U @ Vv[:, 0]))
            if not new:
                return 'infeasible', d, h, it
            rows += new
        self.stats['maxit_hit'] += 1
        return 'undecided', d, h, maxit

    def decide(self, E):
        """Returns 'infeasible-exact', 'feasible' or 'undecided' (+ info)."""
        if E in self.cache:
            return self.cache[E]
        if self.exact_infeasible(E):
            self.stats['cached_exact'] += 1
            self.cache[E] = ('infeasible-exact', None)
            return self.cache[E]
        status, d, h, it = self.lp_decide(E)
        if status == 'feasible':
            self.stats['feasible'] += 1
            out = ('feasible', d)
        elif status == 'infeasible':
            H = hmat(h) + (-d / 6.0) * np.eye(3)
            Hx = self.exact_H(H)
            ok = self.ok_mask(Hx)
            if E & ~ok == 0 and sum(Hx[i][i][0] for i in range(3)) < 0:
                self.certs.append((ok, Hx))
                self.stats['new_certs'] += 1
                out = ('infeasible-exact', d)
            else:
                self.stats['cert_exact_fail'] += 1
                out = ('infeasible-numerical-only', d)
        else:
            self.stats['undecided'] += 1
            out = ('undecided', d)
        self.cache[E] = out
        return out
