"""Robust (conservative) replacement for search/povm_check.Cone.feasible.

Original oracle: Clarabel primal feasibility SDP; anything other than an
'optimal'/'optimal_inaccurate' status (including solver exceptions) is read
as INFEASIBLE.  A false 'infeasible' would make the branch-and-bound max
weight W too small and the Farley bound too large (unsound direction).

Here every 'infeasible' verdict is re-checked: we solve the dual
    min Re tr H  s.t.  s^H H s >= 0 (eligible special lines s),
                       U^H H U >= 0 (eligible planes, U orthonormal 3x2),
                       -I <= H <= I,
and accept 'infeasible' ONLY if the returned H, after the exact shift
H' = H + viol*I that repairs every constraint violation, still has
tr H' = tr H + 3*viol < -CERT_TOL (a numerically verified separating
hyperplane).  Otherwise the set is declared FEASIBLE (conservative: W can
only grow, so the Farley bound can only shrink and stays valid).
Imports the track's code; modifies nothing on disk."""
import os
import sys
import numpy as np

SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
from common import *   # noqa  (puts search/ on the path, imports PC = povm_check)
import cvxpy as cp

CERT_TOL = 1e-7
STATS = {'calls': 0, 'primal_feasible': 0, 'primal_infeasible': 0, 'verified_infeasible': 0,
         'overturned': 0, 'dual_fail': 0, 'min_verified_margin': None}
OVERTURNED = []
_orig = PC.Cone.feasible


def dual_margin(cone, E):
    idx = [g for g in range(len(cone.masks)) if (E >> g) & 1]
    Ls = [g for g in idx if g < cone.nl]
    Ps = [g - cone.nl for g in idx if g >= cone.nl]
    H = cp.Variable((3, 3), hermitian=True)
    I3 = np.eye(3)
    cons = [I3 - H >> 0, H + I3 >> 0]
    for g in Ls:
        s = cone.lines[g]
        cons.append(cp.real(cp.trace(np.outer(s, s.conj()) @ H)) >= 0)
    for p in Ps:
        U = cone.planes[p]
        Y = cp.Variable((2, 2), hermitian=True)
        cons += [Y == U.conj().T @ H @ U, Y >> 0]
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if H.value is None:
        return None
    Hv = np.asarray(H.value)
    Hv = (Hv + Hv.conj().T) / 2
    viol = 0.0
    for g in Ls:
        s = cone.lines[g]
        viol = max(viol, -float(np.real(np.vdot(s, Hv @ s))))
    for p in Ps:
        U = cone.planes[p]
        M = U.conj().T @ Hv @ U
        viol = max(viol, -float(np.linalg.eigvalsh((M + M.conj().T) / 2).min()))
    viol = max(viol, 0.0)
    return float(np.real(np.trace(Hv))) + 3 * viol


def robust_feasible(self, E):
    if E in self.cache:
        return self.cache[E]
    STATS['calls'] += 1
    ok = _orig(self, E)
    if ok:
        STATS['primal_feasible'] += 1
        return True
    STATS['primal_infeasible'] += 1
    m = dual_margin(self, E)
    if m is None:
        STATS['dual_fail'] += 1
        STATS['overturned'] += 1
        OVERTURNED.append((E, None))
        self.cache[E] = True
        return True
    if m < -CERT_TOL:
        STATS['verified_infeasible'] += 1
        mv = STATS['min_verified_margin']
        STATS['min_verified_margin'] = -m if mv is None else min(mv, -m)
        self.cache[E] = False
        return False
    STATS['overturned'] += 1
    OVERTURNED.append((E, m))
    self.cache[E] = True
    return True


def install():
    PC.Cone.feasible = robust_feasible


def reset():
    for k in STATS:
        STATS[k] = 0 if k != 'min_verified_margin' else None
    OVERTURNED.clear()
