#!/usr/bin/env python3
"""Independent re-implementation (F1-3 stress verification) of W for the
seven-basis Fourier configuration: standard basis + diag(1,1,zeta^b) F, b=0..5.

Nothing is imported from the track's code.  Model: a word w (one ray per
Alice basis) is excludable at G iff G lies in K(w) = sum_{a in w} PSD(a^perp)
(any vector killing the word is perpendicular to one of its rays, so the
special-line generators add nothing for a single word).  W = {G : G in K(w)
for all 2187 words}.

Coordinates: real 9-vector, Frobenius isometry
  [G00, G11, G22, s Re G01, s Re G02, s Re G12, s Im G01, s Im G02, s Im G12], s = sqrt2.
"""
import itertools
import os
import numpy as np
from scipy import sparse
import clarabel

os.environ.setdefault('OMP_NUM_THREADS', '1')

W3 = np.exp(2j * np.pi / 3)
Z6 = np.exp(1j * np.pi / 3)
S2 = np.sqrt(2.0)
PAIRS = [(0, 1), (0, 2), (1, 2)]


def hv(M):
    M = np.asarray(M)
    v = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    v += [S2 * M[i, j].real for i, j in PAIRS]
    v += [S2 * M[i, j].imag for i, j in PAIRS]
    return np.array(v, float)


def vh(v):
    M = np.diag([v[0], v[1], v[2]]).astype(complex)
    for k, (i, j) in enumerate(PAIRS):
        z = (v[3 + k] + 1j * v[6 + k]) / S2
        M[i, j] = z
        M[j, i] = np.conj(z)
    return M


def bases():
    """List of 7 bases, each a list of 3 unit vectors (the u's)."""
    F = np.array([[W3 ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    out = [[np.eye(3, dtype=complex)[:, k] for k in range(3)]]
    for b in range(6):
        Bm = np.diag([1, 1, Z6 ** b]) @ F
        out.append([Bm[:, k] for k in range(3)])
    return out


def steered_rays():
    return [[np.conj(u) for u in B] for B in bases()]


def perp_basis(a):
    """3x2 isometry onto a^perp."""
    a = a / np.linalg.norm(a)
    # null space of a^dagger
    _, _, vt = np.linalg.svd(a.conj().reshape(1, 3))
    V = vt[1:].conj().T          # 3 x 2, columns orthonormal, orthogonal to a
    assert np.allclose(a.conj() @ V, 0, atol=1e-12)
    return V


def plane_block(V):
    """9x4 matrix mapping (p, s, q, r) of X = [[p, q+ir],[q-ir, s]] to hv(V X V^dagger)."""
    v1, v2 = V[:, 0], V[:, 1]
    cols = [np.outer(v1, v1.conj()), np.outer(v2, v2.conj()),
            np.outer(v1, v2.conj()) + np.outer(v2, v1.conj()),
            1j * np.outer(v1, v2.conj()) - 1j * np.outer(v2, v1.conj())]
    return np.array([hv(c) for c in cols]).T


class Fourier:
    def __init__(self):
        self.rays = steered_rays()                    # 7 x 3
        self.blocks = [[plane_block(perp_basis(a)) for a in B] for B in self.rays]
        self.words = list(itertools.product(range(3), repeat=7))
        self.nw = len(self.words)

    # -------------------------------------------------------- one word cone
    def word_dist(self, w, G):
        """Frobenius distance from G to K(w) (0 iff excludable).  Returns (dist, status)."""
        g = hv(G)
        Ms = [self.blocks[x][o] for x, o in enumerate(w)]
        M = np.hstack(Ms)                 # 9 x 28
        n = 1 + 28
        rows, bs, cones = [], [], []
        A1 = np.zeros((10, n)); A1[0, 0] = -1.0; A1[1:, 1:] = M
        rows.append(A1); bs.append(np.concatenate([[0.0], g])); cones.append(clarabel.SecondOrderConeT(10))
        for q in range(7):
            A3 = np.zeros((4, n)); o = 1 + 4 * q
            # (p+s, p-s, 2q, 2r) in SOC(4)
            A3[0, o] = -1; A3[0, o + 1] = -1
            A3[1, o] = -1; A3[1, o + 1] = 1
            A3[2, o + 2] = -2
            A3[3, o + 3] = -2
            rows.append(A3); bs.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
        A = sparse.csc_matrix(np.vstack(rows))
        b = np.concatenate(bs)
        P = sparse.csc_matrix((n, n))
        c = np.zeros(n); c[0] = 1.0
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
        st.max_iter = 300
        sol = clarabel.DefaultSolver(P, c, A, b, cones, st).solve()
        x = np.array(sol.x)
        # independent residual check of the primal: rebuild sum of PSD pieces exactly
        Xs = []
        tot = np.zeros((3, 3), complex)
        for q in range(7):
            p_, s_, q_, r_ = x[1 + 4 * q: 5 + 4 * q]
            X = np.array([[p_, q_ + 1j * r_], [q_ - 1j * r_, s_]])
            # project onto PSD to get an honest feasible point
            ev, U = np.linalg.eigh(X)
            X = (U * np.maximum(ev, 0)) @ U.conj().T
            x_, o_ = q, w[q]
            V = perp_basis(self.rays[x_][o_])
            tot += V @ X @ V.conj().T
        resid = float(np.linalg.norm(tot - G))
        return resid, float(x[0]), str(sol.status)

    def scan(self, G, words=None, tol=1e-7):
        """Return list of (resid, w) with resid > tol (resid = ||G - honest PSD decomposition||_F)."""
        bad = []
        dmax = 0.0
        ws = range(self.nw) if words is None else words
        for i in ws:
            r, t, s = self.word_dist(self.words[i], G)
            dmax = max(dmax, r)
            if r > tol:
                bad.append((r, i))
        return sorted(bad, reverse=True), dmax

    # -------------------------------------------------------- dual certificate
    def dual_cert(self, w, G):
        """min Tr(Z G) s.t. V_a^dag Z V_a >= 0 for a in w, ||Z||_F <= 1 (cvxpy/Clarabel).
        Returns (value, Z, min eigenvalue over the 7 compressions of the returned Z)."""
        import cvxpy as cp
        Zr = cp.Variable((3, 3), symmetric=True)
        Zi = cp.Variable((3, 3))
        cons = [Zi == -Zi.T]
        Z = Zr + 1j * Zi
        for x, o in enumerate(w):
            V = perp_basis(self.rays[x][o])
            Cm = V.conj().T @ Z @ V
            # 2x2 Hermitian PSD via real 4x4 embedding
            R = cp.bmat([[cp.real(Cm), -cp.imag(Cm)], [cp.imag(Cm), cp.real(Cm)]])
            cons.append((R + R.T) / 2 >> 0)
        cons.append(cp.norm(cp.hstack([cp.vec(Zr), cp.vec(Zi)]), 2) <= 1)
        obj = cp.Minimize(cp.real(cp.trace(Z @ G)))
        prob = cp.Problem(obj, cons)
        prob.solve(solver=cp.CLARABEL)
        Zv = Zr.value + 1j * Zi.value
        Zv = (Zv + Zv.conj().T) / 2
        mins = []
        for x, o in enumerate(w):
            V = perp_basis(self.rays[x][o])
            mins.append(np.linalg.eigvalsh(V.conj().T @ Zv @ V).min())
        return float(np.real(np.trace(Zv @ G))), Zv, float(min(mins))

    # -------------------------------------------------------- support SDP over W (all words)
    def support(self, D, words=None, extra=None, tol=1e-9, max_iter=400, verbose=False):
        """min <D, G> over {Tr G = 1, G in K(w) for w in words} + extra linear constraints
        extra: list of (a (9,), b) meaning a . hv(G) <= b.  Returns (status, G, obj)."""
        ws = list(range(self.nw)) if words is None else list(words)
        nwds = len(ws)
        nx = 9 + 28 * nwds
        # equality rows: trace; for each word 9 rows  g - M x_w = 0
        eq_r, eq_c, eq_v, beq = [], [], [], []
        row = 0
        for j in range(3):
            eq_r.append(row); eq_c.append(j); eq_v.append(1.0)
        beq.append(1.0); row += 1
        for k, i in enumerate(ws):
            w = self.words[i]
            M = np.hstack([self.blocks[x][o] for x, o in enumerate(w)])
            off = 9 + 28 * k
            for rr in range(9):
                eq_r.append(row + rr); eq_c.append(rr); eq_v.append(1.0)
                for cc in range(28):
                    if M[rr, cc] != 0.0:
                        eq_r.append(row + rr); eq_c.append(off + cc); eq_v.append(-M[rr, cc])
                beq.append(0.0)
            row += 9
        neq = row
        # inequalities (nonneg cone): extra
        in_r, in_c, in_v, bin_ = [], [], [], []
        nin = 0
        if extra:
            for a, bb in extra:
                for j in range(9):
                    if a[j] != 0:
                        in_r.append(nin); in_c.append(j); in_v.append(a[j])
                bin_.append(bb); nin += 1
        # SOC(4) rows
        so_r, so_c, so_v = [], [], []
        r0 = 0
        for k in range(nwds):
            for q in range(7):
                o = 9 + 28 * k + 4 * q
                so_r += [r0, r0, r0 + 1, r0 + 1, r0 + 2, r0 + 3]
                so_c += [o, o + 1, o, o + 1, o + 2, o + 3]
                so_v += [-1, -1, -1, 1, -2, -2]
                r0 += 4
        nso = r0
        Aeq = sparse.csc_matrix((eq_v, (eq_r, eq_c)), shape=(neq, nx))
        blocks = [Aeq]
        bvec = [np.array(beq)]
        cones = [clarabel.ZeroConeT(neq)]
        if nin:
            blocks.append(sparse.csc_matrix((in_v, (in_r, in_c)), shape=(nin, nx)))
            bvec.append(np.array(bin_)); cones.append(clarabel.NonnegativeConeT(nin))
        blocks.append(sparse.csc_matrix((so_v, (so_r, so_c)), shape=(nso, nx)))
        bvec.append(np.zeros(nso))
        cones += [clarabel.SecondOrderConeT(4)] * (7 * nwds)
        A = sparse.vstack(blocks).tocsc()
        b = np.concatenate(bvec)
        c = np.zeros(nx); c[:9] = hv(D)
        P = sparse.csc_matrix((nx, nx))
        st = clarabel.DefaultSettings(); st.verbose = verbose
        st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol; st.max_iter = max_iter
        sol = clarabel.DefaultSolver(P, c, A, b, cones, st).solve()
        G = vh(np.array(sol.x[:9])) if sol.x is not None and len(sol.x) else None
        return str(sol.status), G, float(sol.obj_val)


def monomial_group(rays, tol=1e-9):
    """All maps G -> U G U^dag (U = P diag(1,z2,z3), z sixth roots) or with conjugation
    that map the set of bases (as sets of rays) onto itself."""
    def ray_key(v):
        return v / np.linalg.norm(v)

    def same(u, v):
        return abs(abs(np.vdot(u, v)) - 1) < 1e-8

    flat = [(x, o, a) for x, B in enumerate(rays) for o, a in enumerate(B)]
    out = []
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for za in range(12):
            for zb in range(12):
                U = Pm @ np.diag([1, np.exp(2j * np.pi * za / 12), np.exp(2j * np.pi * zb / 12)])
                for cj in (False, True):
                    ok = True
                    bmap = {}
                    for x, B in enumerate(rays):
                        imgs = [U @ (np.conj(a) if cj else a) for a in B]
                        found = None
                        for x2, B2 in enumerate(rays):
                            if all(any(same(im, a2) for a2 in B2) for im in imgs):
                                found = x2
                                break
                        if found is None:
                            ok = False
                            break
                        bmap[x] = found
                    if ok and len(set(bmap.values())) == len(rays):
                        out.append((U, cj, P, (za, zb)))
    return out
