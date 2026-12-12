#!/usr/bin/env python3
"""Independent max-weight pricing at G = I by a MILP (verifier N3).

max  sum_w mu_w z_w  over word sets T = {w : z_w = 1} excludable by ONE Bob
POVM at G = I, i.e.  I = sum_g c_g v_g v_g^dag + sum_a U_a M_a U_a^dag  with
c_g > 0 only for lines g hitting every word of T and M_a != 0 only for rays a
contained in every word of T.  Lines: ALL common perpendiculars of pairs of
non-parallel Alice rays (geom.py, exact incidences).  The 2x2 PSD blocks M_a
are relaxed to a polyhedral OUTER approximation (tangent planes of the
second-order cone at K directions), so the MILP optimum is an UPPER bound on
the true max weight (a valid relaxation).  Any solution with weight > 1 is
re-checked by an exact-conic SDP (cvxpy).
NUMERICAL (HiGHS MILP).  Usage:  milp_price.py  mu.json  out.json  [K] [time]
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402

PAIRS = [(0, 1), (0, 2), (1, 2)]


def hv(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     M[0, 1].real, M[0, 1].imag, M[0, 2].real, M[0, 2].imag,
                     M[1, 2].real, M[1, 2].imag])


def plane_basis(a):
    a = np.asarray(a, dtype=complex)
    a = a / np.linalg.norm(a)
    # Gram-Schmidt on standard basis vectors against a
    out = []
    for e in np.eye(3, dtype=complex):
        u = e - a * np.vdot(a, e)
        for q in out:
            u = u - q * np.vdot(q, u)
        if np.linalg.norm(u) > 1e-6:
            out.append(u / np.linalg.norm(u))
        if len(out) == 2:
            break
    U = np.array(out).T
    assert np.allclose(U.conj().T @ U, np.eye(2)) and np.allclose(a.conj() @ U, 0)
    return U


def plane_cols(U):
    u1, u2 = U[:, 0], U[:, 1]
    o11 = np.outer(u1, u1.conj())
    o22 = np.outer(u2, u2.conj())
    o12 = np.outer(u1, u2.conj())
    o21 = np.outer(u2, u1.conj())
    # variables (alpha, gamma, br, bi): M = [[alpha, br + i bi], [br - i bi, gamma]]
    return np.array([hv(o11), hv(o22), hv(o12 + o21), hv(1j * o12 - 1j * o21)]).T


def fib_sphere(K):
    i = np.arange(K) + 0.5
    phi = np.arccos(1 - 2 * i / K)
    th = np.pi * (1 + 5 ** 0.5) * i
    return np.stack([np.cos(th) * np.sin(phi), np.sin(th) * np.sin(phi), np.cos(phi)], 1)


class Pricer:
    def __init__(self, C, K=400):
        self.C = C
        self.K = K
        self.nl = len(C.lines)
        self.nd = len(C.distinct)
        self.Lv = np.array([hv(np.outer(v, v.conj())) for v in C.linef]).T     # 9 x nl
        self.U = [plane_basis(geom.normf(d[0])) for d in C.distinct]
        self.Pc = [plane_cols(U) for U in self.U]                              # 9 x 4 each
        self.hitL = [set(C.hit_line(g)) for g in range(self.nl)]
        self.hitP = [set(C.hit_plane(d)) for d in range(self.nd)]
        self.dirs = fib_sphere(K)

    def solve(self, mu, time_limit=600, extra_cuts=None, forbid=None):
        C = self.C
        words = [i for i in range(C.nw) if mu[i] > 1e-12]
        nW = len(words)
        nl, nd = self.nl, self.nd
        # variable layout
        oc = 0
        oy = oc + nl
        op = oy + nl
        om = op + nd           # 4 per plane
        oz = om + 4 * nd
        nv = oz + nW
        rows, lo, hi = [], [], []

        def addrow(d, l, h):
            rows.append(d)
            lo.append(l)
            hi.append(h)
        # decomposition of I
        Iv = hv(np.eye(3))
        for r in range(9):
            d = {}
            for g in range(nl):
                if abs(self.Lv[r, g]) > 1e-15:
                    d[oc + g] = self.Lv[r, g]
            for a in range(nd):
                for k in range(4):
                    if abs(self.Pc[a][r, k]) > 1e-15:
                        d[om + 4 * a + k] = self.Pc[a][r, k]
            addrow(d, Iv[r], Iv[r])
        # c_g <= y_g
        for g in range(nl):
            addrow({oc + g: 1.0, oy + g: -1.0}, -np.inf, 0.0)
        # plane blocks: outer approximation of PSD, diag <= p_a, trace <= 2 p_a
        for a in range(nd):
            al, ga, br, bi = om + 4 * a, om + 4 * a + 1, om + 4 * a + 2, om + 4 * a + 3
            addrow({al: 1.0, op + a: -1.0}, -np.inf, 0.0)
            addrow({ga: 1.0, op + a: -1.0}, -np.inf, 0.0)
            for n in self.dirs:
                # (al + ga) - n0 (al - ga) - n1 2 br - n2 2 bi >= 0
                addrow({al: 1 - n[0], ga: 1 + n[0], br: -2 * n[1], bi: -2 * n[2]}, 0.0, np.inf)
            if extra_cuts and a in extra_cuts:
                for n in extra_cuts[a]:
                    addrow({al: 1 - n[0], ga: 1 + n[0], br: -2 * n[1], bi: -2 * n[2]}, 0.0, np.inf)
        # linking z_w <= 1 - y_g (g misses w),  z_w <= 1 - p_a (a not in w)
        for j, wi in enumerate(words):
            miss_l = [g for g in range(nl) if wi not in self.hitL[g]]
            miss_p = [a for a in range(nd) if wi not in self.hitP[a]]
            for g in miss_l:
                addrow({oz + j: 1.0, oy + g: 1.0}, -np.inf, 1.0)
            for a in miss_p:
                addrow({oz + j: 1.0, op + a: 1.0}, -np.inf, 1.0)
            # aggregated valid cut: trace of the part missing w <= 3 (1 - z_w)
            d = {oz + j: 3.0}
            for g in miss_l:
                d[oc + g] = 1.0
            for a in miss_p:
                d[om + 4 * a] = d.get(om + 4 * a, 0) + 1.0
                d[om + 4 * a + 1] = d.get(om + 4 * a + 1, 0) + 1.0
            addrow(d, -np.inf, 3.0)
        if forbid:
            for zs in forbid:      # no-good cuts on z patterns (sets proven infeasible)
                d = {oz + words.index(wi): 1.0 for wi in zs if wi in words}
                addrow(d, -np.inf, len(d) - 1)
        nr = len(rows)
        A = sp.lil_matrix((nr, nv))
        for r, d in enumerate(rows):
            for k, v in d.items():
                A[r, k] = v
        A = A.tocsr()
        cobj = np.zeros(nv)
        for j, wi in enumerate(words):
            cobj[oz + j] = -mu[wi]
        lb = np.zeros(nv)
        ub = np.ones(nv)
        ub[oc:oc + nl] = 1.0
        for a in range(nd):
            lb[om + 4 * a + 2] = -1.0
            lb[om + 4 * a + 3] = -1.0
        integ = np.zeros(nv)
        integ[oy:oy + nl] = 1
        integ[op:op + nd] = 1
        t = time.time()
        res = milp(cobj, constraints=[LinearConstraint(A, lo, hi)], integrality=integ,
                   bounds=Bounds(lb, ub),
                   options={'time_limit': time_limit, 'mip_rel_gap': 1e-7, 'disp': False})
        out = {'status': int(res.status), 'message': res.message, 'time': round(time.time() - t, 1),
               'nrows': nr, 'nvars': nv, 'nwords_support': nW}
        if res.x is not None:
            x = res.x
            out['obj'] = float(-res.fun)
            out['dual_bound'] = float(-res.mip_dual_bound) if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else None
            out['T'] = [wi for j, wi in enumerate(words) if x[oz + j] > 0.5]
            out['lines_used'] = [g for g in range(nl) if x[oc + g] > 1e-7]
            out['planes_used'] = [a for a in range(nd) if x[op + a] > 0.5 and (x[om + 4 * a] + x[om + 4 * a + 1]) > 1e-7]
            out['blocks'] = {a: [float(x[om + 4 * a + k]) for k in range(4)] for a in out['planes_used']}
        return out


def exact_feasible(C, P, T, solver='CLARABEL'):
    """Conic test I in C(T) with true PSD blocks: min residual ||sum - I||_F (cvxpy)."""
    import cvxpy as cp
    Ls = [g for g in range(P.nl) if all(w in P.hitL[g] for w in T)]
    Ps = [a for a in range(P.nd) if all(w in P.hitP[a] for w in T)]
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = np.zeros((3, 3), dtype=complex)
    terms = []
    if Ls:
        terms.append(sum(c[q] * np.outer(C.linef[g], C.linef[g].conj()) for q, g in enumerate(Ls)))
    for X, a in zip(Xs, Ps):
        U = P.U[a]
        terms.append(U @ X @ U.conj().T)
    expr = sum(terms) if terms else expr
    R = expr - np.eye(3)
    t = cp.Variable()
    cons = [X >> 0 for X in Xs] + [cp.norm(cp.hstack([cp.real(cp.vec(R)), cp.imag(cp.vec(R))]), 2) <= t]
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver=solver)
    return {'resid': float(prob.value), 'status': prob.status, 'nlines': len(Ls), 'nplanes': len(Ps)}


if __name__ == '__main__':
    mup, outp = sys.argv[1], sys.argv[2]
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 900
    d = json.load(open(mup))
    mu = np.array(d['final_mu'] if 'final_mu' in d else d['mu'])
    C = geom.Config([10, 11, 12, 14, 16, 19])
    if 'words' in d:
        assert [tuple(w) for w in d['words']] == C.words
    P = Pricer(C, K)
    log = {'sum_mu': float(mu.sum()), 'K': K, 'rounds': []}
    extra = {}
    for rnd in range(6):
        r = P.solve(mu, tl, extra_cuts=extra)
        rec = dict(r)
        if 'T' in r:
            rec['weight_T'] = float(mu[r['T']].sum())
            if rec['weight_T'] > 1 + 1e-6:
                ex = exact_feasible(C, P, r['T'])
                rec['exact_check'] = ex
                ex2 = exact_feasible(C, P, r['T'], solver='SCS')
                rec['exact_check_scs'] = ex2
        log['rounds'].append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k not in ('T',)}), flush=True)
        json.dump(log, open(outp, 'w'), indent=1)
        if 'T' not in r or rec['weight_T'] <= 1 + 1e-6:
            break
        if rec['exact_check']['resid'] < 1e-6:
            log['refuting_set'] = r['T']
            break
        # spurious (outer approximation): add tangent cuts at the used blocks
        for a, (al, ga, br, bi) in r['blocks'].items():
            vec = np.array([al - ga, 2 * br, 2 * bi])
            if np.linalg.norm(vec) > 1e-12:
                extra.setdefault(a, []).append(vec / np.linalg.norm(vec))
    json.dump(log, open(outp, 'w'), indent=1)
