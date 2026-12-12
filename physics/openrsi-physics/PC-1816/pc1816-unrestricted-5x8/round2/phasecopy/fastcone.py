"""Direct-Clarabel version of search/povm_check.Cone (same generators, same
semantics, no CVXPY canonicalisation).

G in C(E) = cone{ v v^dag : v special line in E } + sum{ PSD(a^perp) : a in E }
is an SOCP: 9 real equalities, c_q >= 0, and each 2x2 Hermitian block
[[y1, y3 + i y4], [y3 - i y4, y2]] >= 0  <=>  (y1 + y2, y1 - y2, 2 y3, 2 y4) in SOC(4).
Status policy (numerical): Solved/AlmostSolved -> feasible;
PrimalInfeasible/AlmostPrimalInfeasible -> infeasible; anything else ->
`unknown_feasible` (default True: conservative for LOWER bounds, since
declaring a feasible set infeasible could only raise an LP bound).
"""
import numpy as np
import scipy.sparse as sp

import common as CM  # noqa: F401  (sets sys.path)
from evaluator import same_ray  # noqa: E402

import clarabel  # noqa: E402

_FEAS = None
_INFEAS = None


def _status_sets():
    global _FEAS, _INFEAS
    if _FEAS is None:
        S = clarabel.SolverStatus
        _FEAS = {S.Solved, S.AlmostSolved}
        _INFEAS = {S.PrimalInfeasible, S.AlmostPrimalInfeasible}
    return _FEAS, _INFEAS


def herm_vec(M):
    """9 real coordinates of a 3x3 Hermitian matrix."""
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def plane_basis(a):
    _, _, vh = np.linalg.svd(np.asarray(a).conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


_E = [np.array([[1, 0], [0, 0]], dtype=complex), np.array([[0, 0], [0, 1]], dtype=complex),
      np.array([[0, 1], [1, 0]], dtype=complex), np.array([[0, 1j], [-1j, 0]], dtype=complex)]


def plane_cols(U):
    return np.array([herm_vec(U @ B @ U.conj().T) for B in _E]).T      # 9 x 4


def solve_member(G, line_vecs, plane_Us, unknown_feasible=True, return_sol=False):
    """Is the Hermitian G in cone{v v^dag} + sum PSD(range U)?"""
    feas, infeas = _status_sets()
    nL, nP = len(line_vecs), len(plane_Us)
    n = nL + 4 * nP
    if n == 0:
        return False
    cols = []
    for v in line_vecs:
        cols.append(herm_vec(np.outer(v, np.conj(v)))[:, None])
    for U in plane_Us:
        cols.append(plane_cols(U))
    Aeq = np.hstack(cols)                                   # 9 x n
    blocks = [sp.csc_matrix(Aeq)]
    b = [herm_vec(np.asarray(G, dtype=complex))]
    cones = [clarabel.ZeroConeT(9)]
    if nL:
        blocks.append(sp.hstack([-sp.identity(nL), sp.csc_matrix((nL, 4 * nP))]) if nP else -sp.identity(nL))
        b.append(np.zeros(nL))
        cones.append(clarabel.NonnegativeConeT(nL))
    T = np.array([[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]], dtype=float)
    for p in range(nP):
        row = sp.lil_matrix((4, n))
        row[:, nL + 4 * p: nL + 4 * p + 4] = -T
        blocks.append(row.tocsc())
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    A = sp.vstack(blocks).tocsc()
    bb = np.concatenate(b)
    P = sp.csc_matrix((n, n))
    q = np.zeros(n)
    st = clarabel.DefaultSettings()
    st.verbose = False
    solver = clarabel.DefaultSolver(P, q, A, bb, cones, st)
    sol = solver.solve()
    if sol.status in feas:
        ok = True
    elif sol.status in infeas:
        ok = False
    else:
        ok = unknown_feasible
    if return_sol:
        return ok, sol
    return ok


class FastCone:
    """Drop-in replacement for povm_check.Cone(C, G) (feasible(E) on bitmasks)."""

    def __init__(self, C, G=None, unknown_feasible=True):
        self.C = C
        self.G = np.eye(3, dtype=complex) if G is None else np.asarray(G, dtype=complex)
        self.unknown_feasible = unknown_feasible
        S = C.special_lines()
        self.lines = S
        distinct = []
        for a in C.rays:
            if not any(same_ray(a, c, C.tol) for c in distinct):
                distinct.append(a)
        self.distinct = distinct
        self.planes = [plane_basis(a) for a in distinct]
        self.masks = [C.hit_mask(s) for s in S] + [C.hit_mask(None, ray=a) for a in distinct]
        self.nl = len(S)
        self.cache = {}
        self.n_unknown = 0

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            self.cache[E] = False
            return False
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        ok, sol = solve_member(self.G, [self.lines[g] for g in Ls], [self.planes[p] for p in Ps],
                               self.unknown_feasible, return_sol=True)
        feas, infeas = _status_sets()
        if sol.status not in feas and sol.status not in infeas:
            self.n_unknown += 1
        self.cache[E] = ok
        return ok


def word_elig(cone, w):
    e = 0
    for g, m in enumerate(cone.masks):
        if (m >> w) & 1:
            e |= 1 << g
    return e


def unexcludable_words(C, cone):
    """Indices of words not excludable at the cone's G (single-word test)."""
    bad = []
    for w in range(len(C.words)):
        if not cone.feasible(word_elig(cone, w)):
            bad.append(w)
    return bad


def word_planes_feasible(cone, w, unknown_feasible=True):
    """Single word: G in sum_x PSD(a_x^perp) (lines are redundant here)."""
    C = cone.C
    Us = []
    seen = []
    for x, o in enumerate(C.words[w]):
        s = C.slot.index((x, o))
        a = C.rays[s]
        if any(same_ray(a, b, C.tol) for b in seen):
            continue
        seen.append(a)
        Us.append(plane_basis(a))
    return solve_member(cone.G, [], Us, unknown_feasible)
