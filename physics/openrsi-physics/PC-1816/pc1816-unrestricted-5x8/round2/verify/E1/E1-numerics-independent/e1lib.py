"""Independent re-implementation (verifier E1-numerics-independent).

Configuration: E57 bases [10,11,12,14,16,19], rays (zeta^k0, zeta^k1, zeta^k2)/sqrt3,
zeta = exp(i pi/3), exponents typed in from results.json (cross-checked against
search/library_sweep in the log).  At G = I conjugating all rays changes nothing,
so the steered-convention conjugation is irrelevant here.

Generators of C(T) (own derivation):
  lines  = the 18 Alice rays (perpendicular to the other two rays of their basis)
           + conj(a x b) for rays a, b of different bases (deduplicated projectively);
  planes = a^perp for each Alice ray a (eligible only if a is in every word of T).
A line v hits word w iff v is orthogonal to some ray of w.

Oracle: I in C(E) decided by the DUAL problem
   min Tr H  s.t.  v^dag H v >= 0 (v in E),  U_a^dag H U_a PSD (a^perp in E),  ||h||_2 <= 1
(value 0 <=> feasible; value < 0 <=> strict separator).  Lines-only sets: HiGHS LP with a
box normalisation.  Sets with planes: SOCP with 2x2 blocks as second-order cones, solved
by SCS (DPP-parametrised, compiled once); Clarabel (through cvxpy) used as second opinion
for borderline values.
"""
import itertools
import os

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import numpy as np

ZETA = np.exp(1j * np.pi / 3)
EXP = [[[0, 0, 0], [0, 2, 4], [0, 4, 2]],
       [[0, 0, 1], [0, 2, 5], [0, 4, 3]],
       [[0, 0, 2], [0, 2, 0], [0, 4, 4]],
       [[0, 0, 4], [0, 2, 2], [0, 4, 0]],
       [[0, 1, 0], [0, 3, 4], [0, 5, 2]],
       [[0, 1, 3], [0, 3, 1], [0, 5, 5]]]
NX = 6
NO = 3
NW = 3 ** NX
TOL = 1e-9

R = [[ZETA ** np.array(k) / np.sqrt(3) for k in B] for B in EXP]
RAYS = [(x, j) for x in range(NX) for j in range(NO)]          # 18 rays, ray id = 3x+j
RV = [R[x][j] for (x, j) in RAYS]

WORDS = list(itertools.product(range(NO), repeat=NX))           # index = sum w_x 3^(5-x)
WIDX = {w: i for i, w in enumerate(WORDS)}


def word_index(w):
    return WIDX[tuple(w)]


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


# ray -> mask of words containing it
RAYMASK = []
for (x, j) in RAYS:
    m = 0
    for i, w in enumerate(WORDS):
        if w[x] == j:
            m |= 1 << i
    RAYMASK.append(m)


def _check_basis():
    for x in range(NX):
        B = np.array(R[x])
        assert np.allclose(B @ B.conj().T, np.eye(3)), x


_check_basis()


def build_lines():
    cand = [RV[r] for r in range(18)]
    for r1 in range(18):
        for r2 in range(r1 + 1, 18):
            if RAYS[r1][0] == RAYS[r2][0]:
                continue
            v = np.conj(np.cross(RV[r1], RV[r2]))
            nv = np.linalg.norm(v)
            assert nv > 1e-6
            cand.append(v / nv)
    lines = []
    for v in cand:
        dup = False
        for u in lines:
            if abs(abs(np.vdot(u, v)) - 1) < 1e-9:
                dup = True
                break
        if not dup:
            lines.append(v)
    # incidences, with a gap check (values in Z[omega]-type rings are either 0 or bounded away)
    inc = []
    gap_min = 9.0
    zero_max = 0.0
    for v in lines:
        s = []
        for r in range(18):
            ip = abs(np.vdot(RV[r], v))
            if ip < 1e-7:
                s.append(r)
                zero_max = max(zero_max, ip)
            else:
                gap_min = min(gap_min, ip)
        inc.append(s)
    return lines, inc, gap_min, zero_max


LINES, INC, GAP_MIN, ZERO_MAX = build_lines()
NL = len(LINES)
NP = 18
NG = NL + NP

# hit masks over words
HIT = []
for s in INC:
    m = 0
    for r in s:
        m |= RAYMASK[r]
    HIT.append(m)
for r in range(18):
    HIT.append(RAYMASK[r])                                    # plane a^perp hits words containing a

# per word: mask of generators hitting it
ELIG = [0] * NW
for g, m in enumerate(HIT):
    for w in bits(m):
        ELIG[w] |= 1 << g


def plane_basis(a):
    # orthonormal basis of a^perp
    M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
    U, S, Vh = np.linalg.svd(M)
    return U[:, :2]


PLANES = [plane_basis(RV[r]) for r in range(18)]

# real parametrisation of Hermitian H by h in R^9
HBASIS = []
for k in range(9):
    H = np.zeros((3, 3), dtype=complex)
    if k < 3:
        H[k, k] = 1
    else:
        (i, j) = [(0, 1), (0, 2), (1, 2)][(k - 3) % 3]
        if k < 6:
            H[i, j] = H[j, i] = 1
        else:
            H[i, j] = 1j
            H[j, i] = -1j
    HBASIS.append(H)


def hmat(h):
    return sum(h[k] * HBASIS[k] for k in range(9))


# line rows: v^dag H v = LROW[l] . h
LROW = np.array([[np.real(np.vdot(v, Hk @ v)) for Hk in HBASIS] for v in LINES])
# plane blocks: p = u1^dag H u1, r = u2^dag H u2, q = u1^dag H u2
PROW = []
for U in PLANES:
    u1, u2 = U[:, 0], U[:, 1]
    p = np.array([np.real(np.vdot(u1, Hk @ u1)) for Hk in HBASIS])
    r = np.array([np.real(np.vdot(u2, Hk @ u2)) for Hk in HBASIS])
    q = np.array([np.vdot(u1, Hk @ u2) for Hk in HBASIS])
    PROW.append((p, r, q.real, q.imag))
TRROW = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], dtype=float)


def gens_of(T):
    """Generator mask eligible for word set T (bitmask over words)."""
    E = (1 << NG) - 1
    for w in bits(T):
        E &= ELIG[w]
        if not E:
            break
    return E


def T_of(E):
    """Words hit by every generator in E."""
    T = (1 << NW) - 1
    for g in bits(E):
        T &= HIT[g]
    return T


# ---------------------------------------------------------------- oracle
class Oracle:
    def __init__(self, solver='SCS'):
        import cvxpy as cp
        self.cp = cp
        self.solver = solver
        h = cp.Variable(9)
        s = cp.Parameter(NG, nonneg=True)
        cons = [cp.norm(h, 2) <= 1]
        M = 2.0                         # |v^dag H v| <= ||H||_F <= sqrt2 ||h||
        cons.append(LROW @ h >= M * (s[:NL] - 1))
        for a in range(NP):
            p, r, qr, qi = PROW[a]
            sh = M * (1 - s[NL + a])
            P = p @ h + sh
            Rr = r @ h + sh
            cons.append(cp.SOC(P + Rr, cp.hstack([P - Rr, 2 * (qr @ h), 2 * (qi @ h)])))
        self.h, self.s = h, s
        self.prob = cp.Problem(cp.Minimize(TRROW @ h), cons)
        self.nsolve = 0

    def value(self, E, solver=None):
        sv = np.zeros(NG)
        for g in bits(E):
            sv[g] = 1.0
        self.s.value = sv
        sol = solver or self.solver
        kw = {}
        if sol == 'SCS':
            kw = dict(eps_abs=1e-9, eps_rel=1e-9, max_iters=200000)
        self.prob.solve(solver=sol, **kw)
        self.nsolve += 1
        return float(self.prob.value), np.array(self.h.value)

    def certify(self, E, H):
        """Check a separator h numerically: lines >= -tol, plane blocks PSD >= -tol, Tr < 0."""
        Hm = hmat(H)
        worst = 0.0
        for g in bits(E):
            if g < NL:
                worst = min(worst, float(LROW[g] @ H))
            else:
                U = PLANES[g - NL]
                worst = min(worst, float(np.linalg.eigvalsh(U.conj().T @ Hm @ U).min()))
        return float(TRROW @ H), worst


def lp_value(E):
    """Lines-only dual LP with box normalisation (HiGHS).  Returns min Tr H."""
    from scipy.optimize import linprog
    L = [g for g in bits(E) if g < NL]
    if not L:
        return -1.0
    A = -LROW[L]
    res = linprog(TRROW, A_ub=A, b_ub=np.zeros(len(L)), bounds=[(-1, 1)] * 9, method='highs')
    assert res.status == 0, res.message
    return float(res.fun)


def lp_primal(E):
    """Lines-only primal: I = sum c_l v_l v_l^dag, c >= 0.  Returns (feasible, residual, c)."""
    from scipy.optimize import linprog
    L = [g for g in bits(E) if g < NL]
    if not L:
        return False, None, None
    # hvec(I) in the h-dual coordinates: Tr(H_k M) for M = sum c_l v_l v_l^dag
    A = LROW[L].T          # row k: Tr(H_k v v^dag)
    b = np.array([np.real(np.trace(Hk)) for Hk in HBASIS])
    res = linprog(np.zeros(len(L)), A_eq=A, b_eq=b, bounds=[(0, None)] * len(L), method='highs')
    if res.status != 0:
        return False, None, None
    c = res.x
    resid = float(np.abs(A @ c - b).max())
    return True, resid, c


# ---------------------------------------------------------------- symmetry
def symmetry_group():
    """All maps v -> D P v (D = diag of sixth roots, P permutation), optionally composed with
    complex conjugation, that map the set of 18 rays to itself and bases to bases.
    Returns list of word permutations (as lists) and the number of maps tested."""
    perms = []
    tested = 0
    seen = set()
    for P in itertools.permutations(range(3)):
        Pm = np.zeros((3, 3))
        for i, pi in enumerate(P):
            Pm[pi, i] = 1
        for d in itertools.product(range(6), repeat=2):
            D = np.diag(ZETA ** np.array((0,) + d))
            U = D @ Pm
            for conj in (False, True):
                tested += 1
                img = {}
                ok = True
                for r in range(18):
                    v = U @ RV[r]
                    if conj:
                        v = np.conj(v)
                    found = None
                    for r2 in range(18):
                        if abs(abs(np.vdot(RV[r2], v)) - 1) < 1e-9:
                            found = r2
                            break
                    if found is None:
                        ok = False
                        break
                    img[r] = found
                if not ok:
                    continue
                # bases to bases
                bmap = {}
                for x in range(NX):
                    xs = {RAYS[img[3 * x + j]][0] for j in range(3)}
                    if len(xs) != 1:
                        ok = False
                        break
                    bmap[x] = xs.pop()
                if not ok:
                    continue
                wp = [0] * NW
                for i, w in enumerate(WORDS):
                    w2 = [0] * NX
                    for x in range(NX):
                        (x2, j2) = RAYS[img[3 * x + w[x]]]
                        w2[x2] = j2
                    wp[i] = WIDX[tuple(w2)]
                key = tuple(wp)
                if key not in seen:
                    seen.add(key)
                    perms.append(wp)
    return perms, tested


def apply_perm_mask(mask, wp):
    out = 0
    for w in bits(mask):
        out |= 1 << wp[w]
    return out


def word_orbits(perms):
    orb = [-1] * NW
    orbits = []
    for w in range(NW):
        if orb[w] >= 0:
            continue
        o = sorted({p[w] for p in perms} | {w})
        for u in o:
            orb[u] = len(orbits)
        orbits.append(o)
    return orb, orbits
