#!/usr/bin/env python3
"""Track F1 common infrastructure: the seven-basis Fourier configuration
(standard basis + diag(1,1,zeta^b) F, b = 0..5), its words, generators
(special lines + planes), symmetry group, and a fast cone-feasibility test.

Conventions follow ROOT/search/povm_check.Cone (steered rays, trace
normalisation is free here: callers pass G with any positive trace).
Word sets are Python ints (bit i = word i) and numpy bool arrays.
"""
import itertools
import json
import os
import sys
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
SEARCH = os.path.join(ROOT, 'search')
for p in (FAM, SEARCH):
    if p not in sys.path:
        sys.path.insert(0, p)

import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import povm_check as PC  # noqa: E402

NAME = 'mubF6_s6:000|001|002|003|004|005'
NW = 2187


def load_alice():
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_queue1.json')))}
    return FC.distinct_bases(RE.to_alice(cfgs[NAME]['alice']))


def popcount(x):
    return int(x).bit_count()


def bits_to_bool(x, n=NW):
    out = np.zeros(n, dtype=bool)
    i = 0
    while x:
        low = x & -x
        out[low.bit_length() - 1] = True
        x ^= low
    return out


def bool_to_bits(b):
    x = 0
    for i in np.nonzero(b)[0]:
        x |= 1 << int(i)
    return x


class Setup:
    """Configuration data: rays, words, generators, masks, symmetries."""

    def __init__(self):
        self.alice = load_alice()
        self.C = FC.Config(self.alice)
        C = self.C
        assert len(C.words) == NW and C.m == 7
        cone = PC.Cone(C, None)
        self.cone0 = cone
        self.lines = [np.asarray(v) for v in cone.lines]
        self.planes = cone.planes                      # list of 3x2
        self.nl = cone.nl
        self.ng = len(cone.masks)
        self.masks = list(cone.masks)                  # python ints
        self.mask_bool = np.array([bits_to_bool(m) for m in self.masks])   # ng x NW
        self.elig_bool = np.ascontiguousarray(self.mask_bool.T)            # NW x ng
        # distinct rays for planes (in the order used by Cone)
        distinct = []
        for a in C.rays:
            if not any(FC.same_ray(a, c, C.tol) for c in distinct):
                distinct.append(a)
        self.plane_rays = distinct
        # word x generator eligibility (bool ng x NW) and per-word generator sets
        self.elig_word = [0] * NW
        for g, m in enumerate(self.masks):
            x = m
            while x:
                low = x & -x
                self.elig_word[low.bit_length() - 1] |= 1 << g
                x ^= low
        self.words = C.words
        self.widx = {w: i for i, w in enumerate(C.words)}
        # real 9-vectors of the generators (for the cone test)
        self.line_vec = np.array([herm_vec(np.outer(v, v.conj())) for v in self.lines])   # nl x 9
        self.plane_blocks = []
        for U in self.planes:
            u1, u2 = U[:, 0], U[:, 1]
            cols = [herm_vec(np.outer(u1, u1.conj())), herm_vec(np.outer(u2, u2.conj())),
                    herm_vec(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())),
                    herm_vec(1j * (np.outer(u1, u2.conj()) - np.outer(u2, u1.conj())))]
            self.plane_blocks.append(np.array(cols).T)     # 9 x 4
        self._sym = None

    # ------------------------------------------------------------ helpers
    def closure(self, E):
        """Words hit by every generator in bitmask E."""
        clo = (1 << NW) - 1
        x = E
        while x:
            low = x & -x
            clo &= self.masks[low.bit_length() - 1]
            x ^= low
        return clo

    def elig(self, T):
        """Generators hitting every word of the word bitmask T."""
        E = (1 << self.ng) - 1
        x = T
        while x:
            low = x & -x
            E &= self.elig_word[low.bit_length() - 1]
            x ^= low
            if E == 0:
                break
        return E

    def gen_list(self, E):
        return [g for g in range(self.ng) if (E >> g) & 1]

    # ------------------------------------------------------------ symmetries
    def symmetries(self):
        """Monomial unitaries U = P diag(1, z2, z3) (z in 6th roots), with or
        without complex conjugation, mapping the set of Alice bases onto
        itself.  Returns list of dicts with U, conj, ray perm, word perm,
        generator perm."""
        if self._sym is not None:
            return self._sym
        C = self.C
        z = [np.exp(2j * np.pi * k / 6) for k in range(6)]
        out = []
        seen = set()

        def ray_index(v):
            for s, a in enumerate(C.rays):
                if abs(abs(np.vdot(a, v)) - 1) < 1e-8:
                    return s
            return None

        for P in itertools.permutations(range(3)):
            Pm = np.eye(3)[list(P)]
            for a in range(6):
                for b in range(6):
                    U = Pm @ np.diag([1, z[a], z[b]])
                    for cj in (False, True):
                        img = []
                        ok = True
                        for s, r in enumerate(C.rays):
                            t = ray_index(U @ (np.conj(r) if cj else r))
                            if t is None:
                                ok = False
                                break
                            img.append(t)
                        if not ok:
                            continue
                        xmap = {}
                        for s, t in enumerate(img):
                            x, o = C.slot[s]
                            x2, o2 = C.slot[t]
                            if xmap.setdefault(x, x2) != x2:
                                ok = False
                                break
                        if not ok or len(set(xmap.values())) != C.m:
                            continue
                        wp = np.empty(NW, dtype=np.int64)
                        for i, w in enumerate(C.words):
                            w2 = [None] * C.m
                            for x, o in enumerate(w):
                                s = C.slot.index((x, o))
                                x2, o2 = C.slot[img[s]]
                                w2[x2] = o2
                            wp[i] = self.widx[tuple(w2)]
                        key = tuple(wp.tolist())
                        if key in seen:
                            continue
                        seen.add(key)
                        # generator permutation
                        gp = []
                        for g in range(self.ng):
                            if g < self.nl:
                                v = self.lines[g]
                                v2 = U @ (np.conj(v) if cj else v)
                                t = None
                                for h in range(self.nl):
                                    if abs(abs(np.vdot(self.lines[h], v2)) - 1) < 1e-8:
                                        t = h
                                        break
                            else:
                                a_ = self.plane_rays[g - self.nl]
                                a2 = U @ (np.conj(a_) if cj else a_)
                                t = None
                                for h, c_ in enumerate(self.plane_rays):
                                    if abs(abs(np.vdot(c_, a2)) - 1) < 1e-8:
                                        t = self.nl + h
                                        break
                            assert t is not None
                            gp.append(t)
                        out.append({'U': U, 'conj': cj, 'P': P, 'phase': (a, b), 'ray_perm': img,
                                    'word_perm': wp, 'gen_perm': gp})
        self._sym = out
        return out

    def act_G(self, s, G):
        U = s['U']
        Gc = np.conj(G) if s['conj'] else G
        return U @ Gc @ U.conj().T

    def stabilizer(self, G, tol=1e-9):
        return [s for s in self.symmetries() if np.linalg.norm(self.act_G(s, G) - G) < tol]

    def perm_mask(self, mask, wp):
        out = 0
        x = mask
        while x:
            low = x & -x
            out |= 1 << int(wp[low.bit_length() - 1])
            x ^= low
        return out

    def perm_gens(self, E, gp):
        out = 0
        x = E
        while x:
            low = x & -x
            out |= 1 << gp[low.bit_length() - 1]
            x ^= low
        return out


# ------------------------------------------------------------ Hermitian vectorisation
IU = [(0, 1), (0, 2), (1, 2)]


def herm_vec(M):
    """Real 9-vector of a Hermitian 3x3 matrix: diag, sqrt2 Re offdiag, sqrt2 Im offdiag
    (an isometry for the Frobenius inner product)."""
    M = np.asarray(M)
    v = [M[0, 0].real, M[1, 1].real, M[2, 2].real]
    v += [np.sqrt(2) * M[i, j].real for i, j in IU]
    v += [np.sqrt(2) * M[i, j].imag for i, j in IU]
    return np.array(v, dtype=float)


def vec_herm(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    for k, (i, j) in enumerate(IU):
        z = (v[3 + k] + 1j * v[6 + k]) / np.sqrt(2)
        M[i, j] = z
        M[j, i] = np.conj(z)
    return M


# ------------------------------------------------------------ fast cone test (Clarabel)
def cone_feasible(S, E, G, tol=1e-7, want_dist=False):
    """Is G in cone(E)?  Solves  min t  s.t. || G - sum_lines c v v^* - sum_planes U X U^* ||_F <= t,
    c >= 0, X >= 0 (2x2 Hermitian as SOC(4)).  Returns (feasible, dist)."""
    import clarabel
    from scipy import sparse
    gl = [g for g in range(S.ng) if (E >> g) & 1]
    Ls = [g for g in gl if g < S.nl]
    Ps = [g - S.nl for g in gl if g >= S.nl]
    if not gl:
        return False, float('inf')
    nL, nP = len(Ls), len(Ps)
    n = 1 + nL + 4 * nP           # t, c, plane params
    gvec = herm_vec(G)
    # residual r = gvec - M x ; SOC: (t, r) in SOC(10)
    M = np.zeros((9, nL + 4 * nP))
    if nL:
        M[:, :nL] = S.line_vec[Ls].T
    for q, p in enumerate(Ps):
        M[:, nL + 4 * q: nL + 4 * q + 4] = S.plane_blocks[p]
    rows = []
    b = []
    cones = []
    # SOC(10): s = (t, gvec - M x)  ->  A x_full + s = b  with s0 = t => A row0 = -e_t, b0 = 0
    A1 = np.zeros((10, n))
    A1[0, 0] = -1.0
    A1[1:, 1:] = M
    b1 = np.concatenate([[0.0], gvec])
    rows.append(A1)
    b.append(b1)
    cones.append(clarabel.SecondOrderConeT(10))
    if nL:
        A2 = np.zeros((nL, n))
        A2[:, 1:1 + nL] = -np.eye(nL)
        rows.append(A2)
        b.append(np.zeros(nL))
        cones.append(clarabel.NonnegativeConeT(nL))
    for q in range(nP):
        A3 = np.zeros((4, n))
        o = 1 + nL + 4 * q
        # (a+d, a-d, 2b, 2c) in SOC(4)
        A3[0, o] = -1; A3[0, o + 1] = -1
        A3[1, o] = -1; A3[1, o + 1] = 1
        A3[2, o + 2] = -2
        A3[3, o + 3] = -2
        rows.append(A3)
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    A = sparse.csc_matrix(np.vstack(rows))
    bb = np.concatenate(b)
    P = sparse.csc_matrix((n, n))
    q = np.zeros(n)
    q[0] = 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10
    st.tol_gap_rel = 1e-10
    st.tol_feas = 1e-10
    solver = clarabel.DefaultSolver(P, q, A, bb, cones, st)
    sol = solver.solve()
    t = sol.x[0] if sol.x is not None and len(sol.x) else float('inf')
    scale = max(1.0, float(np.linalg.norm(gvec)))
    ok = t <= tol * scale
    if want_dist:
        return ok, float(t), sol
    return ok, float(t)


class FastCone:
    """Cached cone(E) membership for a fixed G (any positive trace)."""

    def __init__(self, S, G, tol=1e-7):
        self.S = S
        self.G = np.asarray(G, dtype=complex)
        self.tol = tol
        self.cache = {}
        self.masks = S.masks
        self.nsdp = 0

    def feasible(self, E):
        r = self.cache.get(E)
        if r is not None:
            return r
        S = self.S
        # quick rank test: generators must span C^3 (G is positive definite)
        gl = [g for g in range(S.ng) if (E >> g) & 1]
        span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        ok, d = cone_feasible(S, E, self.G, self.tol)
        self.nsdp += 1
        self.cache[E] = ok
        return ok


def gellmann():
    L = []
    for i in range(3):
        for j in range(i + 1, 3):
            M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1; L.append(M)
            M = np.zeros((3, 3), complex); M[i, j] = -1j; M[j, i] = 1j; L.append(M)
    L.append(np.diag([1, -1, 0]).astype(complex))
    L.append(np.diag([1, 1, -2]).astype(complex) / np.sqrt(3))
    return L


def G_from_coords(x):
    """Trace-one Hermitian G = I/3 + sum_k x_k lambda_k / 2 (Gell-Mann, Tr(l_k l_j) = 2 delta)."""
    L = gellmann()
    G = np.eye(3, dtype=complex) / 3
    for k in range(8):
        G = G + 0.5 * x[k] * L[k]
    return G


def coords_from_G(G):
    L = gellmann()
    return np.array([np.trace(G @ l).real for l in L])


# ------------------------------------------------------------ general SDP builder (Clarabel)
def _svec_real6_rows():
    """Linear map g (9-vector herm_vec of G) -> svec of the real 6x6 representation
    R = [[A,-B],[B,A]] (G = A + iB), Clarabel PSDTriangle convention (upper triangle,
    column-major, off-diagonals scaled by sqrt2).  Returns (Mmap 21x9, idx of identity)."""
    def R_of(g):
        G = vec_herm(g)
        A, B = G.real, G.imag
        return np.block([[A, -B], [B, A]])
    rows = []
    basis = np.eye(9)
    cols = []
    for k in range(9):
        R = R_of(basis[k])
        sv = []
        for j in range(6):
            for i in range(j + 1):
                sv.append(R[i, j] if i == j else np.sqrt(2) * R[i, j])
        cols.append(sv)
    Mmap = np.array(cols).T        # 21 x 9
    Rid = np.block([[np.eye(3), np.zeros((3, 3))], [np.zeros((3, 3)), np.eye(3)]])
    sid = []
    for j in range(6):
        for i in range(j + 1):
            sid.append(Rid[i, j] if i == j else np.sqrt(2) * Rid[i, j])
    return Mmap, np.array(sid)


_SV6 = None


class GProblem:
    """Builds  { G Hermitian 3x3 : Tr G = 1, G - eps I >= 0 (optional),
                 G in cone(E_i) for given generator sets E_i,
                 G in K(w) (word cones) for given words }
    with a linear objective <D, G> (min), solved by Clarabel."""

    def __init__(self, S):
        self.S = S
        self.blocks = []      # list of (M (9 x k), nL) : G - M x = 0, x[:nL] >= 0, rest plane SOC blocks

    def add_cone(self, E):
        S = self.S
        gl = [g for g in range(S.ng) if (E >> g) & 1]
        Ls = [g for g in gl if g < S.nl]
        Ps = [g - S.nl for g in gl if g >= S.nl]
        M = np.zeros((9, len(Ls) + 4 * len(Ps)))
        if Ls:
            M[:, :len(Ls)] = S.line_vec[Ls].T
        for q, p in enumerate(Ps):
            M[:, len(Ls) + 4 * q: len(Ls) + 4 * q + 4] = S.plane_blocks[p]
        self.blocks.append((M, len(Ls), len(Ps)))

    def add_word(self, w):
        """Word cone K(w) = sum of the plane PSD cones of its rays."""
        S = self.S
        C = S.C
        Ps = []
        for x, o in enumerate(S.words[w]):
            s = C.slot.index((x, o))
            a = C.rays[s]
            for h, c_ in enumerate(S.plane_rays):
                if abs(abs(np.vdot(c_, a)) - 1) < 1e-8:
                    Ps.append(h)
                    break
        M = np.zeros((9, 4 * len(Ps)))
        for q, p in enumerate(Ps):
            M[:, 4 * q: 4 * q + 4] = S.plane_blocks[p]
        self.blocks.append((M, 0, len(Ps)))

    def solve(self, D=None, eps=None, extra_lin=None, verbose=False, tol=1e-9, max_iter=200, ball=None):
        """min <D,G> (D Hermitian, default 0).  eps: require G - eps I >= 0.
        ball: (G0, r) require ||G - G0||_F <= r.
        extra_lin: list of (a (9,), b) meaning a.g <= b.  Returns (status, G, obj, sol)."""
        import clarabel
        from scipy import sparse
        global _SV6
        if _SV6 is None:
            _SV6 = _svec_real6_rows()
        nx = 9 + sum(M.shape[1] for M, _, _ in self.blocks)
        Arows, b, cones = [], [], []
        # trace = 1 (zero cone)
        zero_rows = []
        zb = []
        r = np.zeros(nx); r[:3] = 1.0
        zero_rows.append(r); zb.append(1.0)
        off = 9
        for M, nL, nP in self.blocks:
            k = M.shape[1]
            R = np.zeros((9, nx))
            R[:, :9] = np.eye(9)
            R[:, off:off + k] = -M
            zero_rows.extend(list(R)); zb.extend([0.0] * 9)
            off += k
        Arows.append(np.array(zero_rows)); b.append(np.array(zb)); cones.append(clarabel.ZeroConeT(len(zb)))
        # nonneg for line coefficients, SOC for planes
        off = 9
        nn_rows = []
        soc = []
        for M, nL, nP in self.blocks:
            for j in range(nL):
                r = np.zeros(nx); r[off + j] = -1.0
                nn_rows.append(r)
            for q in range(nP):
                o = off + nL + 4 * q
                A3 = np.zeros((4, nx))
                A3[0, o] = -1; A3[0, o + 1] = -1
                A3[1, o] = -1; A3[1, o + 1] = 1
                A3[2, o + 2] = -2
                A3[3, o + 3] = -2
                soc.append(A3)
            off += M.shape[1]
        if extra_lin:
            for a, bb in extra_lin:
                r = np.zeros(nx); r[:9] = a
                nn_rows.append(r)
        if nn_rows:
            Arows.append(np.array(nn_rows))
            bvec = np.zeros(len(nn_rows))
            if extra_lin:
                bvec[len(nn_rows) - len(extra_lin):] = [bb for _, bb in extra_lin]
            b.append(bvec)
            cones.append(clarabel.NonnegativeConeT(len(nn_rows)))
        for A3 in soc:
            Arows.append(A3); b.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
        if eps is not None:
            Mmap, sid = _SV6
            A6 = np.zeros((21, nx)); A6[:, :9] = -Mmap
            Arows.append(A6); b.append(-eps * sid); cones.append(clarabel.PSDTriangleConeT(6))
        if ball is not None:
            G0, rad = ball
            g0 = herm_vec(G0)
            A4 = np.zeros((10, nx)); A4[1:, :9] = -np.eye(9)
            Arows.append(A4); b.append(np.concatenate([[rad], -g0])); cones.append(clarabel.SecondOrderConeT(10))
        A = sparse.csc_matrix(np.vstack(Arows))
        bb = np.concatenate(b)
        q = np.zeros(nx)
        if D is not None:
            q[:9] = herm_vec(D)
        P = sparse.csc_matrix((nx, nx))
        st = clarabel.DefaultSettings()
        st.verbose = verbose
        st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
        st.max_iter = max_iter
        solver = clarabel.DefaultSolver(P, q, A, bb, cones, st)
        sol = solver.solve()
        status = str(sol.status)
        G = vec_herm(np.array(sol.x[:9])) if sol.x is not None and len(sol.x) else None
        return status, G, sol.obj_val, sol
