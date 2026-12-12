"""Fast single-word excludability test at a fixed state G (default G = I).

A word with rays a_1..a_k is excludable at G iff G lies in
sum_x PSD(a_x^perp).  Dual (Farkas): the word is NOT excludable iff some
Hermitian H has <H, G> < 0 and U_x^dag H U_x >= 0 for every plane a_x^perp
(U_x a 3x2 orthonormal basis).  We solve
    v = min <H, G>   s.t.  U_x^dag H U_x >= 0 (as 4-dim second-order cones),
                           every real coordinate of H in [-1, 1],
so v in [-3, 0] (G = I) and  v < 0  <=>  dead word.  Numerical (Clarabel,
called directly, no CVXPY).  Exact certificates are produced elsewhere.
"""
import numpy as np
import clarabel
from scipy import sparse

# real coordinates of a 3x3 Hermitian H:
#   0,1,2: H00,H11,H22 ; 3,4: Re/Im H01 ; 5,6: Re/Im H02 ; 7,8: Re/Im H12
_PAIRS = [(0, 1), (0, 2), (1, 2)]


def herm_basis():
    E = []
    for k in range(3):
        M = np.zeros((3, 3), complex); M[k, k] = 1; E.append(M)
    for (k, l) in _PAIRS:
        M = np.zeros((3, 3), complex); M[k, l] = 1; M[l, k] = 1; E.append(M)
        M = np.zeros((3, 3), complex); M[k, l] = 1j; M[l, k] = -1j; E.append(M)
    return E


EB = herm_basis()


def h_to_mat(h):
    return sum(c * E for c, E in zip(h, EB))


def plane_basis(a):
    a = np.asarray(a, complex)
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T


def soc_rows(U):
    """4x9 real matrix L with L h = (p+q, p-q, 2Re z, 2Im z) for U^dag H U = [[p,z],[z*,q]]."""
    L = np.zeros((4, 9))
    for j, E in enumerate(EB):
        C = U.conj().T @ E @ U
        p, q, z = C[0, 0].real, C[1, 1].real, C[0, 1]
        L[:, j] = [p + q, p - q, 2 * z.real, 2 * z.imag]
    return L


_SET = None


def _settings():
    global _SET
    if _SET is None:
        s = clarabel.DefaultSettings()
        s.verbose = False
        s.tol_gap_abs = 1e-10
        s.tol_gap_rel = 1e-10
        s.tol_feas = 1e-10
        _SET = s
    return _SET


def dual_value(Ls, G=None):
    """Ls: list of 4x9 SOC row blocks (one per distinct ray).  Returns (v, h)."""
    if G is None:
        c = np.array([1, 1, 1, 0, 0, 0, 0, 0, 0], float)
    else:
        G = np.asarray(G, complex)
        c = np.array([np.real(np.trace(E @ G)) for E in EB])   # <H,G> = tr(H G)
    k = len(Ls)
    # box: h <= 1 and -h <= 1  -> A x + s = b, s >= 0 : A = [I; -I], b = 1
    A_box = sparse.vstack([sparse.eye(9), -sparse.eye(9)])
    b_box = np.ones(18)
    blocks = [A_box] + [sparse.csc_matrix(-L) for L in Ls]
    A = sparse.vstack(blocks).tocsc()
    b = np.concatenate([b_box, np.zeros(4 * k)])
    cones = [clarabel.NonnegativeConeT(18)] + [clarabel.SecondOrderConeT(4) for _ in range(k)]
    P = sparse.csc_matrix((9, 9))
    solver = clarabel.DefaultSolver(P, c, A, b, cones, _settings())
    sol = solver.solve()
    st = str(sol.status)
    return float(sol.obj_val), np.array(sol.x), st


class RayTable:
    """Precomputed SOC blocks for a list of rays (by index)."""
    def __init__(self, rays):
        self.rays = [np.asarray(r, complex) / np.linalg.norm(r) for r in rays]
        self.L = [soc_rows(plane_basis(r)) for r in self.rays]

    def value(self, idxs, G=None):
        idxs = sorted(set(idxs))
        return dual_value([self.L[i] for i in idxs], G)
