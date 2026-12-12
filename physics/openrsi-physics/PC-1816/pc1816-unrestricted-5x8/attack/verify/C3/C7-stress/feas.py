"""Independent POVM-feasibility oracle at G (default I) for a word set T:
is G in cone{ s s^dag : s eligible special line } + sum_a PSD(a^perp) (a common ray)?
Line-only sets: LP (HiGHS).  With planes: SDP (cvxpy, Clarabel then SCS).
Also: Farkas certificate search  max t  s.t. <s|Y|s> >= t (eligible lines),
V_a^dag Y V_a >= t I (common rays), Tr(Y G) = -1, |Y_ij| <= 50.
t > 0  proves  G not in the cone (exactly checkable after rounding)."""
import numpy as np
from scipy.optimize import linprog

import geom as g


def herm_params(s):
    """Coefficients c (9 reals) with <s|Y|s> = c . y, y = (y11,y22,y33,Re y12,Im y12,Re y13,Im y13,Re y23,Im y23)."""
    s = np.asarray(s)
    c = np.zeros(9)
    c[0], c[1], c[2] = abs(s[0]) ** 2, abs(s[1]) ** 2, abs(s[2]) ** 2
    k = 3
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        z = np.conj(s[i]) * s[j]          # coefficient of Y_ij; Y_ji = conj -> 2 Re(z Y_ij)
        c[k] = 2 * z.real                  # times Re Y_ij
        c[k + 1] = -2 * z.imag             # times Im Y_ij
        k += 2
    return c


def outer_params(s):
    """9 reals of s s^dag in the same parametrisation (matrix entries)."""
    s = np.asarray(s)
    M = np.outer(s, np.conj(s))
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real, M[0, 1].real, M[0, 1].imag,
                     M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def G_params(G):
    G = np.asarray(G, dtype=complex)
    return np.array([G[0, 0].real, G[1, 1].real, G[2, 2].real, G[0, 1].real, G[0, 1].imag,
                     G[0, 2].real, G[0, 2].imag, G[1, 2].real, G[1, 2].imag])


def feasible(Tidx, G=None, tol=1e-9):
    G = np.eye(3) if G is None else G
    Ls, Ps = g.eligible(Tidx)
    if not Ls and not Ps:
        return False
    if not Ps:
        A = np.array([outer_params(g.LINES_N[k]) for k in Ls]).T
        res = linprog(np.zeros(len(Ls)), A_eq=A, b_eq=G_params(G), bounds=(0, None), method='highs')
        return res.status == 0
    return sdp_feasible(Ls, Ps, G)


def sdp_feasible(Ls, Ps, G):
    import cvxpy as cp
    expr = 0
    cons = []
    if Ls:
        c = cp.Variable(len(Ls), nonneg=True)
        expr = expr + sum(c[q] * np.outer(g.LINES_N[k], np.conj(g.LINES_N[k])) for q, k in enumerate(Ls))
    for p in Ps:
        a = g.RAYS_N[p]
        _, _, vh = np.linalg.svd(np.conj(a)[None, :])
        V = np.array([vh[1].conj(), vh[2].conj()]).T
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + V @ X @ V.conj().T
    cons.append(expr == G)
    prob = cp.Problem(cp.Minimize(0), cons)
    for solver in (cp.CLARABEL, cp.SCS):
        try:
            prob.solve(solver=solver)
            if prob.status in ('optimal', 'optimal_inaccurate'):
                return True
            if prob.status in ('infeasible',):
                return False
        except Exception:
            pass
    return False


def certificate(Tidx, G=None):
    """Return (t, Y) maximising the Farkas margin.  t > 0 certifies infeasibility."""
    import cvxpy as cp
    G = np.eye(3) if G is None else np.asarray(G)
    Ls, Ps = g.eligible(Tidx)
    Y = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [cp.real(cp.trace(Y @ G)) == -1, cp.abs(Y) <= 50]
    for k in Ls:
        s = g.LINES_N[k]
        cons.append(cp.real(np.conj(s) @ Y @ s) >= t)
    for p in Ps:
        a = g.RAYS_N[p]
        _, _, vh = np.linalg.svd(np.conj(a)[None, :])
        V = np.array([vh[1].conj(), vh[2].conj()]).T
        cons.append(V.conj().T @ Y @ V - t * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(t.value), Y.value, Ls, Ps
