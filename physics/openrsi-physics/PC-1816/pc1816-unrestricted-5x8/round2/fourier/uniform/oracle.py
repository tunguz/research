"""Numerical cone-feasibility oracles (Clarabel called directly, no CVXPY).

Hermitian 3x3 matrices are stored as real 9-vectors
  hvec(M) = [M00, M11, M22, Re M01, Im M01, Re M02, Im M02, Re M12, Im M12]
and Tr(H G) = sum(TW * hvec(H) * hvec(G)) with TW = [1,1,1,2,2,2,2,2,2].

C(E) = cone{v v^+ : line v in E} + sum{PSD(a^perp) : plane a in E}.
margin_fixed(E, G):   max t  s.t.  G - t I in C(E)          (G fixed)
margin_region(E, R):  max t  s.t.  G - t I in C(E), G in R  (R = polytope
                      {Tr G = 1, Tr(H_i G) >= 0} or a ball)
A target is feasible iff the margin is >= -tol.  Infeasible problems return
-inf.  Numerical only (floating point interior point).
"""
import numpy as np
import scipy.sparse as sp
import clarabel

TW = np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], dtype=float)
IV = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], dtype=float)


def hvec(M):
    M = np.asarray(M)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def hmat(x):
    x = np.asarray(x, dtype=float)
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = x[0], x[1], x[2]
    M[0, 1] = x[3] + 1j * x[4]
    M[0, 2] = x[5] + 1j * x[6]
    M[1, 2] = x[7] + 1j * x[8]
    M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
    return M


def tr(H, G):
    return float(np.real(np.trace(np.asarray(H) @ np.asarray(G))))


SETTINGS = clarabel.DefaultSettings()
SETTINGS.verbose = False
SETTINGS.max_iter = 200
SETTINGS.tol_gap_abs = 1e-9
SETTINGS.tol_gap_rel = 1e-9
SETTINGS.tol_feas = 1e-9


def _solve(P, q, A, b, cones):
    s = clarabel.DefaultSolver(P, q, A, b, cones, SETTINGS)
    return s.solve()


class Oracle:
    def __init__(self, geo):
        self.geo = geo
        self.Lvec = np.array([hvec(np.outer(v, v.conj())) for v in geo.lines_f])          # nl x 9
        self.Pvec = []                                                                   # per plane 4 x 9
        for U in geo.planes_f:
            u1, u2 = U[:, 0], U[:, 1]
            A11 = np.outer(u1, u1.conj())
            A22 = np.outer(u2, u2.conj())
            S12 = np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())
            D12 = 1j * np.outer(u1, u2.conj()) - 1j * np.outer(u2, u1.conj())
            self.Pvec.append(np.array([hvec(A11), hvec(A22), hvec(S12), hvec(D12)]))
        self.cache = {}

    # -------------------------------------------------------------- building blocks
    def _cone_cols(self, E):
        L, Pl = self.geo.gens_of(E)
        cols = [self.Lvec[g] for g in L]
        for p in Pl:
            cols += list(self.Pvec[p])
        return L, Pl, (np.array(cols).T if cols else np.zeros((9, 0)))

    def margin_fixed(self, E, G):
        """distance d = min ||G - X||_F over X in C(E); returns -d (so that
        'margin >= -tol' means feasible)."""
        L, Pl, M = self._cone_cols(E)
        nL, nP = len(L), len(Pl)
        n = nL + 4 * nP + 1                # + r
        g = hvec(G)
        sw = np.sqrt(TW)
        rows = []
        b = []
        cones = []
        if nL:
            Ac = np.zeros((nL, n))
            Ac[:, :nL] = -np.eye(nL)
            rows.append(sp.csc_matrix(Ac))
            b.append(np.zeros(nL))
            cones.append(clarabel.NonnegativeConeT(nL))
        for k in range(nP):
            As = np.zeros((4, n))
            o = nL + 4 * k
            As[0, o], As[0, o + 1] = -1, -1
            As[1, o], As[1, o + 1] = -1, 1
            As[2, o + 2] = -2
            As[3, o + 3] = -2
            rows.append(sp.csc_matrix(As))
            b.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        # SOC: (r, sw*(g - M x)) ; s = b - A x  ->  s0 = r : A row0 = -e_r, b0 = 0
        As = np.zeros((10, n))
        bs = np.zeros(10)
        As[0, -1] = -1
        As[1:, :nL + 4 * nP] = sw[:, None] * M
        bs[1:] = sw * g
        rows.append(sp.csc_matrix(As))
        b.append(bs)
        cones.append(clarabel.SecondOrderConeT(10))
        A = sp.vstack(rows).tocsc()
        bb = np.concatenate(b)
        q = np.zeros(n)
        q[-1] = 1.0
        P = sp.csc_matrix((n, n))
        sol = _solve(P, q, A, bb, cones)
        st = str(sol.status)
        if 'Solved' in st:
            return -float(sol.x[-1])
        return np.nan

    def feasible_fixed(self, E, G, tol=1e-7, key=None):
        k = (E, key)
        if key is not None and k in self.cache:
            return self.cache[k] >= -tol
        if E == 0:
            m = -np.inf
        else:
            m = self.margin_fixed(E, G)
            if np.isnan(m):
                m = -np.inf
        if key is not None:
            self.cache[k] = m
        return m >= -tol


class RegionOracle:
    """Region R = {G : Tr G = 1, Tr(H_i G) >= 0 for H_i in Hs} (optionally also
    ||3G - I||_F <= r).  margin(E) = max t s.t. G - tI in C(E), G in R."""

    def __init__(self, geo, Hs, ball=None, center=None):
        self.geo = geo
        self.base = Oracle(geo)
        self.Hs = [hvec(H) * TW for H in Hs]
        self.ball = ball
        self.center = center
        self.cache = {}
        self.Gfound = {}

    def margin(self, E):
        """-min ||G - X||_F over X in C(E), G in R (Tr G = 1)."""
        L, Pl, M = self.base._cone_cols(E)
        nL, nP = len(L), len(Pl)
        nc = nL + 4 * nP
        n = nc + 9 + 1                     # cone vars, G, r
        ig = nc
        ir = nc + 9
        sw = np.sqrt(TW)
        rows = []
        b = []
        cones = []
        Aeq = np.zeros((1, n))
        Aeq[0, ig:ig + 3] = 1.0
        rows.append(sp.csc_matrix(Aeq))
        b.append(np.array([1.0]))
        cones.append(clarabel.ZeroConeT(1))
        nn = nL + len(self.Hs)
        if nn:
            Ann = np.zeros((nn, n))
            if nL:
                Ann[:nL, :nL] = -np.eye(nL)
            for k, h in enumerate(self.Hs):
                Ann[nL + k, ig:ig + 9] = -h
            rows.append(sp.csc_matrix(Ann))
            b.append(np.zeros(nn))
            cones.append(clarabel.NonnegativeConeT(nn))
        for k in range(nP):
            As = np.zeros((4, n))
            o = nL + 4 * k
            As[0, o], As[0, o + 1] = -1, -1
            As[1, o], As[1, o + 1] = -1, 1
            As[2, o + 2] = -2
            As[3, o + 3] = -2
            rows.append(sp.csc_matrix(As))
            b.append(np.zeros(4))
            cones.append(clarabel.SecondOrderConeT(4))
        As = np.zeros((10, n))
        As[0, ir] = -1
        As[1:, :nc] = sw[:, None] * M
        As[1:, ig:ig + 9] = -np.diag(sw)
        rows.append(sp.csc_matrix(As))
        b.append(np.zeros(10))
        cones.append(clarabel.SecondOrderConeT(10))
        if self.ball is not None:
            c = hvec(self.center if self.center is not None else np.eye(3) / 3)
            As = np.zeros((10, n))
            bs = np.zeros(10)
            bs[0] = self.ball
            for j in range(9):
                As[1 + j, ig + j] = -3 * sw[j]
                bs[1 + j] = -3 * sw[j] * c[j]
            rows.append(sp.csc_matrix(As))
            b.append(bs)
            cones.append(clarabel.SecondOrderConeT(10))
        A = sp.vstack(rows).tocsc()
        bb = np.concatenate(b)
        q = np.zeros(n)
        q[ir] = 1.0
        P = sp.csc_matrix((n, n))
        sol = _solve(P, q, A, bb, cones)
        st = str(sol.status)
        if 'Solved' in st:
            x = np.array(sol.x)
            return -float(x[ir]), hmat(x[ig:ig + 9])
        if 'Infeasible' in st:
            return -np.inf, None
        return np.nan, None

    def feasible(self, E, tol=1e-7):
        if E in self.cache:
            return self.cache[E] >= -tol
        if E == 0:
            m = -np.inf
        else:
            m, G = self.margin(E)
            if np.isnan(m):
                m = -np.inf
            if G is not None and m >= -tol:
                self.Gfound[E] = G
        self.cache[E] = m
        return m >= -tol


class FixedOracle:
    """Adapter with the .feasible(E) interface for a fixed G."""

    def __init__(self, geo, G, tol=1e-7):
        self.base = Oracle(geo)
        self.G = np.asarray(G, dtype=complex)
        self.tol = tol
        self.cache = {}

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E] >= -self.tol
        m = -np.inf if E == 0 else self.base.margin_fixed(E, self.G)
        if np.isnan(m):
            m = -np.inf
        self.cache[E] = m
        return m >= -self.tol


class RegionOracle2:
    """Faster region oracle with G eliminated.  Region R = {Tr G = 1,
    Tr(H_i G) >= 0} [and ||3(G - c)||_F <= r].
    margin(E) = max s  s.t.  G = sum c_l v_l v_l^+ + sum U_p X_p U_p^+ (c >= 0, X_p >= 0),
                Tr G = 1, Tr(H_i G) >= s ||H_i||_F for all i  [, ball].
    C(E) meets R  iff  margin >= 0  (up to tolerance).  Numerical only."""

    def __init__(self, geo, Hs, ball=None, center=None, extra=None):
        self.geo = geo
        self.base = Oracle(geo)
        Hn = []
        for H in Hs:
            H = np.asarray(H)
            Hn.append(H / np.linalg.norm(H))
        self.Hv = np.array([hvec(H) * TW for H in Hn]) if Hn else np.zeros((0, 9))   # ncuts x 9
        self.AL = self.Hv @ self.base.Lvec.T                                           # ncuts x nl
        self.AP = [self.Hv @ P.T for P in self.base.Pvec]                              # each ncuts x 4
        self.trL = self.base.Lvec[:, :3].sum(axis=1)
        self.trP = [P[:, :3].sum(axis=1) for P in self.base.Pvec]
        self.ball = ball
        self.center = center if center is not None else np.eye(3) / 3
        self.cache = {}
        self.Gfound = {}

    def margin(self, E):
        L, Pl = self.geo.gens_of(E)
        nL, nP = len(L), len(Pl)
        nc = nL + 4 * nP
        n = nc + 1                                  # + s
        nh = self.Hv.shape[0]
        # columns of generator coefficients
        Acut = np.zeros((nh, n))
        if nL:
            Acut[:, :nL] = self.AL[:, L]
        for k, p in enumerate(Pl):
            Acut[:, nL + 4 * k: nL + 4 * k + 4] = self.AP[p]
        Acut[:, -1] = -1.0
        trrow = np.zeros((1, n))
        if nL:
            trrow[0, :nL] = self.trL[L]
        for k, p in enumerate(Pl):
            trrow[0, nL + 4 * k: nL + 4 * k + 4] = self.trP[p]
        blocks = [sp.csc_matrix(trrow)]
        b = [np.array([1.0])]
        cones = [clarabel.ZeroConeT(1)]
        nn = nL + nh
        if nn:
            Ann = np.zeros((nn, n))
            if nL:
                Ann[:nL, :nL] = -np.eye(nL)
            Ann[nL:, :] = -Acut
            blocks.append(sp.csc_matrix(Ann))
            b.append(np.zeros(nn))
            cones.append(clarabel.NonnegativeConeT(nn))
        if nP:
            As = np.zeros((4 * nP, n))
            for k in range(nP):
                o = nL + 4 * k
                r = 4 * k
                As[r, o], As[r, o + 1] = -1, -1
                As[r + 1, o], As[r + 1, o + 1] = -1, 1
                As[r + 2, o + 2] = -2
                As[r + 3, o + 3] = -2
            blocks.append(sp.csc_matrix(As))
            b.append(np.zeros(4 * nP))
            cones += [clarabel.SecondOrderConeT(4)] * nP
        if self.ball is not None:
            M = np.zeros((9, n))
            if nL:
                M[:, :nL] = self.base.Lvec[L].T
            for k, p in enumerate(Pl):
                M[:, nL + 4 * k: nL + 4 * k + 4] = self.base.Pvec[p].T
            sw = np.sqrt(TW)
            c = hvec(self.center)
            As = np.zeros((10, n))
            bs = np.zeros(10)
            bs[0] = self.ball
            As[1:, :] = -3 * sw[:, None] * M
            bs[1:] = -3 * sw * c
            blocks.append(sp.csc_matrix(As))
            b.append(bs)
            cones.append(clarabel.SecondOrderConeT(10))
        # bound s <= 1
        Ab = np.zeros((1, n))
        Ab[0, -1] = 1
        blocks.append(sp.csc_matrix(Ab))
        b.append(np.array([1.0]))
        cones.append(clarabel.NonnegativeConeT(1))
        A = sp.vstack(blocks).tocsc()
        bb = np.concatenate(b)
        q = np.zeros(n)
        q[-1] = -1.0
        P = sp.csc_matrix((n, n))
        sol = _solve(P, q, A, bb, cones)
        st = str(sol.status)
        if 'Solved' in st:
            return float(sol.x[-1]), None
        if 'Infeasible' in st:
            return -np.inf, None
        return np.nan, None

    def feasible(self, E, tol=1e-7):
        if E in self.cache:
            return self.cache[E] >= -tol
        if E == 0:
            m = -np.inf
        else:
            m, _ = self.margin(E)
            if np.isnan(m):
                m = -np.inf
        self.cache[E] = m
        return m >= -tol


class RegionOracle3:
    """Region oracle (distance form, G a variable), sparse assembly with the
    polytope block precomputed.  margin(E) = -min ||G - X||_F over
    X in C(E), G in R.  Numerical only."""

    def __init__(self, geo, Hs, ball=None, center=None):
        self.geo = geo
        self.base = Oracle(geo)
        self.nh = len(Hs)
        Hv = np.array([hvec(np.asarray(H) / np.linalg.norm(H)) * TW for H in Hs]) if Hs else np.zeros((0, 9))
        self.cutblock = sp.csc_matrix(-Hv)
        self.ball = ball
        self.center = center if center is not None else np.eye(3) / 3
        self.cache = {}
        self.Gfound = {}
        sw = np.sqrt(TW)
        self.sw = sw

    def margin(self, E, want_G=False):
        L, Pl = self.geo.gens_of(E)
        nL, nP = len(L), len(Pl)
        nc = nL + 4 * nP
        n = 10 + nc                                 # G(9), r, cone vars
        sw = self.sw
        blocks = []
        b = []
        cones = []
        # Tr G = 1
        r0 = sp.csc_matrix((np.ones(3), ([0, 0, 0], [0, 1, 2])), shape=(1, n))
        blocks.append(r0)
        b.append(np.array([1.0]))
        cones.append(clarabel.ZeroConeT(1))
        # cuts and c >= 0
        nn = self.nh + nL
        if nn:
            parts = []
            if self.nh:
                parts.append(sp.hstack([self.cutblock, sp.csc_matrix((self.nh, n - 9))]))
            if nL:
                parts.append(sp.csc_matrix((-np.ones(nL), (np.arange(nL), 10 + np.arange(nL))), shape=(nL, n)))
            blocks.append(sp.vstack(parts))
            b.append(np.zeros(nn))
            cones.append(clarabel.NonnegativeConeT(nn))
        if nP:
            rows, cols, vals = [], [], []
            for k in range(nP):
                o = 10 + nL + 4 * k
                r = 4 * k
                rows += [r, r, r + 1, r + 1, r + 2, r + 3]
                cols += [o, o + 1, o, o + 1, o + 2, o + 3]
                vals += [-1, -1, -1, 1, -2, -2]
            blocks.append(sp.csc_matrix((vals, (rows, cols)), shape=(4 * nP, n)))
            b.append(np.zeros(4 * nP))
            cones += [clarabel.SecondOrderConeT(4)] * nP
        # distance SOC: (r, sw*(M x - G))
        M = np.zeros((9, nc))
        if nL:
            M[:, :nL] = self.base.Lvec[L].T
        for k, p in enumerate(Pl):
            M[:, nL + 4 * k: nL + 4 * k + 4] = self.base.Pvec[p].T
        Ad = np.zeros((10, n))
        Ad[0, 9] = -1
        Ad[1:, 10:] = -sw[:, None] * M
        Ad[1:, :9] = np.diag(sw)
        blocks.append(sp.csc_matrix(Ad))
        b.append(np.zeros(10))
        cones.append(clarabel.SecondOrderConeT(10))
        if self.ball is not None:
            c = hvec(self.center)
            Ab = np.zeros((10, n))
            bs = np.zeros(10)
            bs[0] = self.ball
            Ab[1:, :9] = -3 * np.diag(sw)
            bs[1:] = -3 * sw * c
            blocks.append(sp.csc_matrix(Ab))
            b.append(bs)
            cones.append(clarabel.SecondOrderConeT(10))
        A = sp.vstack(blocks).tocsc()
        bb = np.concatenate(b)
        q = np.zeros(n)
        q[9] = 1.0
        P = sp.csc_matrix((n, n))
        sol = _solve(P, q, A, bb, cones)
        st = str(sol.status)
        if 'Solved' in st:
            x = np.array(sol.x)
            return -float(x[9]), (hmat(x[:9]) if want_G else None)
        if 'Infeasible' in st:
            return -np.inf, None
        return np.nan, None

    def feasible(self, E, tol=1e-7):
        if E in self.cache:
            return self.cache[E] >= -tol
        if E == 0:
            m = -np.inf
        else:
            m, _ = self.margin(E)
            if np.isnan(m):
                m = -np.inf
        self.cache[E] = m
        return m >= -tol


class CompositeOracle:
    """Region feasibility with quick positive tests at witness states (fixed-G
    oracle) before the full region SDP.  Witnesses must lie in the region."""

    def __init__(self, geo, region, witnesses, max_wit=40, tol=1e-7, max_quick=8):
        self.max_quick = max_quick
        self.geo = geo
        self.region = region
        self.fixed = Oracle(geo)
        self.wit = [np.asarray(G, dtype=complex) for G in witnesses]
        self.max_wit = max_wit
        self.tol = tol
        self.cache = {}
        self.stats = {'quick': 0, 'full': 0}

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E] >= -self.tol
        if E == 0:
            self.cache[E] = -np.inf
            return False
        for k, G in enumerate(self.wit[:self.max_quick]):
            m = self.fixed.margin_fixed(E, G)
            if m >= -1e-9:
                self.cache[E] = 0.0
                self.stats['quick'] += 1
                if k > 2:                       # move to front (keep the first 3 fixed)
                    self.wit.insert(3, self.wit.pop(k))
                return True
        m, G = self.region.margin(E, want_G=True)
        self.stats['full'] += 1
        if np.isnan(m):
            m = -np.inf
        self.cache[E] = m
        if m >= -self.tol and G is not None:
            self.wit.insert(3, G)
            if len(self.wit) > self.max_wit:
                self.wit.pop()
        return m >= -self.tol
