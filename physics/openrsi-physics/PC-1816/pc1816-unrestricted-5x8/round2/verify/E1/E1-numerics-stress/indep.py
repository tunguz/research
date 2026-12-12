"""Independent re-implementation (verifier E1-numerics-stress) of the G = I
excludability oracle for the E57 six-basis configuration [10,11,12,14,16,19].

Only the six Alice bases are taken from search/library_sweep (input data).
Everything else is rebuilt here: special lines (common perpendiculars of two
non-parallel Alice rays, deduplicated up to phase), planes a^perp, word masks,
and the decision  I in cone(E)  by a DUAL SOCP with box normalisation:
    min Tr H  s.t.  v^dag H v >= 0 (lines in E),  U^dag H U PSD (planes in E),
                    -1 <= h_k <= 1 (the 9 real parameters of H).
Value 0  <=>  I in cone(E) (the cone is closed: finite sum of closed cones
inside the pointed PSD cone).  A negative value comes with H, which is
re-checked here in floating point (shifted by |Tr H|/6 * I for a margin).
Numerical (Clarabel), independent of core.py / povm_check.py."""
import itertools
import os
import sys

import numpy as np
import scipy.sparse as sp

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
IDX = [10, 11, 12, 14, 16, 19]
TOL = 1e-9


def alice_bases(idx=IDX):
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    LS.init('e57')
    return [[np.array(LS.RAYS[i], dtype=complex) for i in LS.BASES[b]] for b in idx]


def unit(v):
    return v / np.linalg.norm(v)


def same_line(a, b):
    return abs(abs(np.vdot(a, b)) - 1) < 1e-9


class Geo:
    def __init__(self, bases):
        self.bases = [[unit(r) for r in B] for B in bases]
        self.m = len(self.bases)
        self.rays = [(x, o, r) for x, B in enumerate(self.bases) for o, r in enumerate(B)]
        self.words = list(itertools.product(*[range(len(B)) for B in self.bases]))
        self.nb = len(self.words)
        # word masks of "word contains ray (x,o)"
        self.fix = {}
        for x in range(self.m):
            for o in range(len(self.bases[x])):
                self.fix[(x, o)] = sum(1 << i for i, w in enumerate(self.words) if w[x] == o)
        # special lines
        cand = []
        for (x1, o1, a), (x2, o2, b) in itertools.combinations(self.rays, 2):
            if same_line(a, b):
                continue
            v = np.conj(np.cross(a, b))      # orthogonal to a and b:  <a, v> = sum conj(a) v = 0
            v = unit(v)
            assert abs(np.vdot(a, v)) < 1e-9 and abs(np.vdot(b, v)) < 1e-9
            if not any(same_line(v, u) for u in cand):
                cand.append(v)
        self.lines = cand
        self.nl = len(cand)
        self.inc = []
        self.masks = []
        for v in self.lines:
            perp = [(x, o) for (x, o, a) in self.rays if abs(np.vdot(a, v)) < TOL]
            self.inc.append(perp)
            msk = 0
            for k in perp:
                msk |= self.fix[k]
            self.masks.append(msk)
        # planes a^perp: orthonormal basis of the complement of a
        self.planes = []
        self.plane_ray = []
        for (x, o, a) in self.rays:
            M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
            w, V = np.linalg.eigh(M)
            U = V[:, w > 0.5]
            assert U.shape[1] == 2 and np.linalg.norm(U.conj().T @ a) < 1e-12
            self.planes.append(U)
            self.plane_ray.append((x, o))
            self.masks.append(self.fix[(x, o)])
        self.ng = len(self.masks)
        self.elig = [0] * self.nb
        for g, msk in enumerate(self.masks):
            x = msk
            while x:
                low = x & -x
                self.elig[low.bit_length() - 1] |= 1 << g
                x ^= low
        # real parametrisation of Hermitian H: H = sum h_k B_k
        B = []
        for i in range(3):
            M = np.zeros((3, 3), complex); M[i, i] = 1; B.append(M)
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            M = np.zeros((3, 3), complex); M[i, j] = 1; M[j, i] = 1; B.append(M)
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            M = np.zeros((3, 3), complex); M[i, j] = 1j; M[j, i] = -1j; B.append(M)
        self.B = B
        # linear maps: line l -> row r with r.h = v^dag H v
        self.line_rows = np.array([[np.vdot(v, Bk @ v).real for Bk in B] for v in self.lines])
        # plane p -> 4x9 map h -> (k00+k11, k00-k11, 2 Re k01, 2 Im k01), K = U^dag H U
        self.plane_maps = []
        for U in self.planes:
            Ks = [U.conj().T @ Bk @ U for Bk in B]
            rows = np.array([[K[0, 0].real + K[1, 1].real for K in Ks],
                             [K[0, 0].real - K[1, 1].real for K in Ks],
                             [2 * K[0, 1].real for K in Ks],
                             [2 * K[0, 1].imag for K in Ks]])
            self.plane_maps.append(rows)

    def Hmat(self, h):
        return sum(hk * Bk for hk, Bk in zip(h, self.B))

    def T_of(self, E):
        T = (1 << self.nb) - 1
        g = 0
        x = E
        while x:
            low = x & -x
            T &= self.masks[low.bit_length() - 1]
            x ^= low
        return T

    def E_of(self, T):
        E = 0
        for g, msk in enumerate(self.masks):
            if T & ~msk == 0:
                E |= 1 << g
        return E

    def decide(self, E, Gm=None):
        """Returns (verdict, value, info). verdict True = I in cone(E) (value ~ 0),
        False = certified not in cone (value < 0, H checked), None = unclear."""
        import clarabel
        gs = [g for g in range(self.ng) if (E >> g) & 1]
        Ls = [g for g in gs if g < self.nl]
        Ps = [g - self.nl for g in gs if g >= self.nl]
        Gm = np.eye(3) if Gm is None else Gm
        c = np.array([np.trace(Bk @ Gm).real for Bk in self.B])
        rows, cones = [], []
        # Clarabel: A h + s = b, s in cone
        if Ls:
            rows.append(-self.line_rows[Ls]); cones.append(clarabel.NonnegativeConeT(len(Ls)))
        # box -1 <= h <= 1
        rows.append(np.vstack([np.eye(9), -np.eye(9)])); cones.append(clarabel.NonnegativeConeT(18))
        bvec = [np.zeros(len(Ls))] if Ls else []
        bvec.append(np.ones(18))
        for p in Ps:
            rows.append(-self.plane_maps[p]); cones.append(clarabel.SecondOrderConeT(4))
            bvec.append(np.zeros(4))
        A = sp.csc_matrix(np.vstack(rows))
        b = np.concatenate(bvec)
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        solver = clarabel.DefaultSolver(sp.csc_matrix((9, 9)), c, A, b, cones, st)
        sol = solver.solve()
        h = np.array(sol.x)
        val = float(c @ h)
        H = self.Hmat(h)
        trH = float(np.trace(H @ Gm).real)
        # independent check of the certificate
        lmin = min([np.vdot(self.lines[g], H @ self.lines[g]).real for g in Ls], default=np.inf)
        pmin = min([np.linalg.eigvalsh(self.planes[p].conj().T @ H @ self.planes[p])[0] for p in Ps], default=np.inf)
        viol = min(lmin, pmin)
        info = {'status': str(sol.status), 'trH': trH, 'min_constraint': float(viol)}
        if trH < -1e-6:
            # robustified certificate H' = H + s I with s = |Tr HG| / (2 Tr G)
            s = -trH / (2 * np.trace(Gm).real)
            if viol + s > 1e-9:
                return False, val, info
            return None, val, info
        if trH > -1e-8 and str(sol.status) in ('Solved', 'AlmostSolved'):
            return True, val, info
        return None, val, info

    def primal(self, E):
        """Primal decomposition I = sum x_l v v^dag + sum U Y U^dag; returns residual and min weights."""
        import cvxpy as cp
        gs = [g for g in range(self.ng) if (E >> g) & 1]
        Ls = [g for g in gs if g < self.nl]
        Ps = [g - self.nl for g in gs if g >= self.nl]
        x = cp.Variable(len(Ls), nonneg=True) if Ls else None
        Ys = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        expr = 0
        for q, g in enumerate(Ls):
            v = self.lines[g]
            expr = expr + x[q] * np.outer(v, v.conj())
        for Y, p in zip(Ys, Ps):
            U = self.planes[p]
            expr = expr + U @ Y @ U.conj().T
        prob = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + [Y >> 0 for Y in Ys])
        prob.solve(solver=cp.CLARABEL)
        if prob.status not in ('optimal', 'optimal_inaccurate'):
            return {'status': prob.status}
        M = np.zeros((3, 3), complex)
        xs = x.value if Ls else []
        for q, g in enumerate(Ls):
            v = self.lines[g]
            M += max(xs[q], 0) * np.outer(v, v.conj())
        ymin = np.inf
        for Y, p in zip(Ys, Ps):
            U = self.planes[p]
            Yv = (Y.value + Y.value.conj().T) / 2
            ev, EV = np.linalg.eigh(Yv)
            ymin = min(ymin, ev[0])
            Yp = EV @ np.diag(np.maximum(ev, 0)) @ EV.conj().T
            M += U @ Yp @ U.conj().T
        return {'status': prob.status, 'residual': float(np.abs(M - np.eye(3)).max()),
                'min_x': float(min(xs, default=np.inf)), 'min_eig_Y': float(ymin)}


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out
