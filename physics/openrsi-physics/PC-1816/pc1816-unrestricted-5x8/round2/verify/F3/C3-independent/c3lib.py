#!/usr/bin/env python3
"""Independent re-implementation (verifier C3-independent) of the single-setting
exclusion test at G = I for the Alice configuration
    mubF6_s5:000|001|002|004|010
  = standard basis + diag(z^e) F, z = exp(2 pi i/6), e in {000,001,002,004,010}.

Nothing here imports the track's code.  Own choices:
  * rays built from the formula (not read from the track), then only compared
    with the track's config file to fix the word ordering;
  * special lines = conj(a x b) over ALL pairs of distinct rays (any two rays,
    same setting or not), deduplicated;
  * cone test via the DUAL (separator) problem written as a real SOCP in the
    9 real coordinates of a Hermitian Z:
        max -tr Z  s.t.  ||Z||_F <= 1,  v^H Z v >= 0 (lines),
                          U_a^H Z U_a PSD (planes; 2x2 PSD as a 3-dim SOC);
    the optimum is the Frobenius distance from I to the cone C(T);
  * every 'infeasible' verdict is accepted only with a separator Z' = Z + eps I
    verified in plain numpy with strictly positive margins (solver-independent);
  * primal decompositions for the cover columns are re-derived and checked
    directly against the definition of exclusion.
Label: numerical.
"""
import itertools
import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
S_EXP = [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4), (0, 1, 0)]
TOL = 1e-9


def build_bases():
    z = np.exp(2j * np.pi / 6)
    w = np.exp(2j * np.pi / 3)
    bases = [[np.eye(3, dtype=complex)[k] for k in range(3)]]
    for e in S_EXP:
        bases.append([np.array([z ** e[0], z ** e[1] * w ** j, z ** e[2] * w ** (2 * j)]) / np.sqrt(3)
                      for j in range(3)])
    return bases


def herm_basis():
    B = []
    for k in range(3):
        M = np.zeros((3, 3), complex); M[k, k] = 1; B.append(M)
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        M = np.zeros((3, 3), complex); M[i, j] = 1; M[j, i] = 1; B.append(M)
        M = np.zeros((3, 3), complex); M[i, j] = 1j; M[j, i] = -1j; B.append(M)
    return B


HB = herm_basis()
# Frobenius norm of Z = sum th_k HB_k :  ||Z||_F^2 = th_d^2 + 2 * th_off^2
FROB_W = np.array([1, 1, 1] + [np.sqrt(2)] * 6)


def Z_of(th):
    return sum(t * M for t, M in zip(th, HB))


class Geometry:
    def __init__(self):
        self.bases = build_bases()
        self.m = len(self.bases)
        self.rays = [a for B in self.bases for a in B]
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=self.m))
        self.nw = len(self.words)
        W = np.array(self.words)
        # contain[s] = boolean array over words: word contains ray slot s
        self.contain = [W[:, x] == o for (x, o) in self.slot]
        # orthogonality checks within bases
        for B in self.bases:
            for a, b in itertools.combinations(B, 2):
                assert abs(np.vdot(a, b)) < 1e-12
        # distinct rays?
        nd = 0
        for a, b in itertools.combinations(self.rays, 2):
            if abs(abs(np.vdot(a, b)) - 1) < 1e-9:
                nd += 1
        self.coincident_pairs = nd
        # special lines over all pairs of distinct rays
        cands = []
        for a, b in itertools.combinations(self.rays, 2):
            if abs(abs(np.vdot(a, b)) - 1) < 1e-9:
                continue
            v = np.conj(np.cross(a, b))
            v = v / np.linalg.norm(v)
            cands.append(v)
        lines = []
        for v in cands:
            if not any(abs(abs(np.vdot(v, u)) - 1) < 1e-9 for u in lines):
                lines.append(v)
        self.lines = lines
        ov = np.array([[abs(np.vdot(a, v)) for a in self.rays] for v in lines])
        self.ov = ov
        self.incid = [np.where(ov[j] < TOL)[0] for j in range(len(lines))]
        nz = ov[ov >= TOL]
        self.gap = float(nz.min())        # smallest non-zero |<a, v>|
        self.zero_max = float(ov[ov < TOL].max())
        # planes: one per ray (all 18 distinct)
        self.planes = []
        for a in self.rays:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(a.conj() @ U, 0, atol=1e-13)
            assert np.allclose(U.conj().T @ U, np.eye(2), atol=1e-13)
            self.planes.append(U)
        # generator masks (python ints over words, bit i = word i)
        self.nl = len(lines)
        self.ng = self.nl + len(self.rays)
        gm = []
        for j in range(self.nl):
            h = np.zeros(self.nw, bool)
            for s in self.incid[j]:
                h |= self.contain[s]
            gm.append(h)
        for s in range(len(self.rays)):
            gm.append(self.contain[s].copy())
        self.gmask_bool = np.array(gm)             # ng x nw
        self.gmask = [self.to_int(h) for h in gm]
        # per word: bitmask of generators valid for the word
        self.gen_of_word = []
        for i in range(self.nw):
            e = 0
            for g in range(self.ng):
                if self.gmask_bool[g, i]:
                    e |= 1 << g
            self.gen_of_word.append(e)
        # linear data for the SOCP: line rows and plane maps in theta-coords
        self.line_rows = np.array([[np.real(np.vdot(v, M @ v)) for M in HB] for v in lines])
        self.plane_maps = []
        for U in self.planes:
            # U^H Z U = [[p, q],[q*, r]] ; rows give p, r, Re q, Im q
            rows = []
            for M in HB:
                K = U.conj().T @ M @ U
                rows.append([K[0, 0].real, K[1, 1].real, K[0, 1].real, K[0, 1].imag])
            self.plane_maps.append(np.array(rows).T)   # 4 x 9

    def to_int(self, h):
        x = 0
        for i in np.where(h)[0]:
            x |= 1 << int(i)
        return x

    def from_int(self, x):
        h = np.zeros(self.nw, bool)
        for i in range(self.nw):
            if (x >> i) & 1:
                h[i] = True
        return h

    def gens_containing(self, mask_bool):
        """Generators valid for every word of the set (bitmask)."""
        e = 0
        for g in range(self.ng):
            if np.all(self.gmask_bool[g][mask_bool]):
                e |= 1 << g
        return e

    # ------------------------------------------------------------- dual SOCP
    def separator(self, E, solver='CLARABEL'):
        """Solve max -tr Z, ||Z||_F<=1, Z in K*(E).  Returns (d, theta)."""
        import cvxpy as cp
        idx = [g for g in range(self.ng) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        th = cp.Variable(9)
        cons = [cp.SOC(1, cp.multiply(FROB_W, th))]
        if Ls:
            cons.append(self.line_rows[Ls] @ th >= 0)
        for p in Ps:
            Mp = self.plane_maps[p]
            pp, rr, qr, qi = Mp[0] @ th, Mp[1] @ th, Mp[2] @ th, Mp[3] @ th
            cons.append(cp.SOC(pp + rr, cp.hstack([pp - rr, 2 * qr, 2 * qi])))
        obj = cp.Maximize(-(th[0] + th[1] + th[2]))
        prob = cp.Problem(obj, cons)
        if solver == 'SCS':
            prob.solve(solver=cp.SCS, eps=1e-10, max_iters=200000)
        else:
            prob.solve(solver=cp.CLARABEL)
        if th.value is None:
            return None, None
        return float(-(th.value[0] + th.value[1] + th.value[2])), np.array(th.value)

    def verify_separator(self, E, theta):
        """Plain-numpy check: Z' = Z + eps I with tr Z' < 0 and strictly
        positive line/plane constraints.  Returns (ok, margin, info)."""
        Z = Z_of(theta)
        Z = (Z + Z.conj().T) / 2
        d = -np.trace(Z).real
        idx = [g for g in range(self.ng) if (E >> g) & 1]
        vals = []
        for g in idx:
            if g < self.nl:
                v = self.lines[g]
                vals.append(np.real(np.vdot(v, Z @ v)))
            else:
                U = self.planes[g - self.nl]
                K = U.conj().T @ Z @ U
                vals.append(np.linalg.eigvalsh((K + K.conj().T) / 2).min())
        s = min(vals) if vals else 1.0
        if d <= 0:
            return False, d, {'d': d, 's': s}
        # choose eps = max(0,-s) + (d/3 - max(0,-s))/2 ; need eps < d/3
        need = max(0.0, -s)
        if need >= d / 3:
            return False, d / 3 - need, {'d': d, 's': s}
        eps = need + (d / 3 - need) / 2
        Zp = Z + eps * np.eye(3)
        trp = np.trace(Zp).real
        vals2 = []
        for g in idx:
            if g < self.nl:
                v = self.lines[g]
                vals2.append(np.real(np.vdot(v, Zp @ v)))
            else:
                U = self.planes[g - self.nl]
                K = U.conj().T @ Zp @ U
                vals2.append(np.linalg.eigvalsh((K + K.conj().T) / 2).min())
        smin = min(vals2) if vals2 else 1.0
        ok = (trp < -1e-12) and (smin > 1e-12)
        return ok, min(-trp, smin), {'d': d, 's': s, 'eps': eps, 'tr': trp, 'smin': smin}

    # ----------------------------------------------------------- primal SOCP
    def decomposition(self, E):
        """min ||I - S||_F over S in C(E); returns (dist, c (lines), X (planes))."""
        import cvxpy as cp
        idx = [g for g in range(self.ng) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        # real coordinates of a Hermitian matrix in HB: th = coords such that M = sum th HB
        def coords(M):
            return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                             M[0, 1].real, M[0, 1].imag,
                             M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])
        # NB: HB off-diagonal imaginary element has M[i,j] = 1j, so coordinate = Im M[i,j]
        c = cp.Variable(len(Ls), nonneg=True) if Ls else None
        X = [cp.Variable(4) for _ in Ps]           # p, r, Re q, Im q
        expr = np.zeros(9)
        terms = []
        if Ls:
            A = np.array([coords(np.outer(self.lines[g], self.lines[g].conj())) for g in Ls]).T  # 9 x nL
            terms.append(A @ c)
        cons = []
        for k, p in enumerate(Ps):
            U = self.planes[p]
            u0, u1 = U[:, 0], U[:, 1]
            E00 = coords(np.outer(u0, u0.conj()))
            E11 = coords(np.outer(u1, u1.conj()))
            Er = coords(np.outer(u0, u1.conj()) + np.outer(u1, u0.conj()))
            Ei = coords(1j * np.outer(u0, u1.conj()) - 1j * np.outer(u1, u0.conj()))
            # X = [[p, q],[q*, r]], q = qr + i qi ; U X U^H = p u0u0* + r u1u1* + qr(u0u1*+u1u0*) + qi(i u0u1* - i u1u0*)
            Mm = np.array([E00, E11, Er, Ei]).T
            terms.append(Mm @ X[k])
            cons.append(cp.SOC(X[k][0] + X[k][1], cp.hstack([X[k][0] - X[k][1], 2 * X[k][2], 2 * X[k][3]])))
        S = sum(terms)
        Iv = coords(np.eye(3, dtype=complex))
        res = cp.multiply(FROB_W, Iv - S)
        prob = cp.Problem(cp.Minimize(cp.norm(res, 2)), cons)
        prob.solve(solver=cp.CLARABEL)
        cval = None if c is None else np.array(c.value)
        Xval = []
        for k, p in enumerate(Ps):
            pv, rv, qr, qi = X[k].value
            q = qr + 1j * qi
            Xval.append(np.array([[pv, q], [np.conj(q), rv]]))
        return float(prob.value), Ls, cval, Ps, Xval
