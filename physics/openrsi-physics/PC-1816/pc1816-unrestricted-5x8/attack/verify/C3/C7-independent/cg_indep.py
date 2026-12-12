"""Independent all-POVM fractional cover (column generation) for the C7 configuration at G = I/3.

Own formulation (not the track's code):
 * Bob elements WLOG rank-1. A rank-1 element v kills word w iff v is orthogonal to some Alice ray of w.
   Useful v are: the 90 special lines (common perpendiculars of pairs of Alice rays, exact list) or
   generic vectors of an Alice plane a^perp (kill set {a}); generic vectors kill nothing.
 * Column = E(U) for a set U of elements whose cone contains I:  sum_l c_l v_l v_l^dag + sum_a Q_a = I,
   c_l >= 0, Q_a PSD supported on a^perp.
 * Pricing = MILP (HiGHS): binaries u_e, continuous c_l, plane matrices M_a (2x2 Hermitian) with the PSD
   cone replaced by a polyhedral OUTER approximation (tangent cuts u^dag M u >= 0) plus cutting planes.
   The relaxation only enlarges the column set, so the master LP value is a valid LOWER bound
   on the true fractional cover provided pricing is solved to optimality (MIP dual bound <= 1).
 * Symmetry: columns are closed under the 72 exact (anti)unitary symmetries; we add whole orbits.
"""
import json, sys, time, itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds, linprog
from scipy.sparse import lil_matrix, csr_matrix, vstack, hstack, coo_matrix
import zw
from zw import *

LOG = open('cg_indep.log', 'a')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.write(s + '\n'); LOG.flush()

check_config()
lines, S = special_lines()
NL = len(lines)
vl = [tonp(v) / np.linalg.norm(tonp(v)) for v in lines]
ra = [tonp(a) / np.linalg.norm(tonp(a)) for a in RAYS]
# elements: 0..NL-1 lines, NL..NL+20 planes
NE = NL + NRAY
ES = list(S) + [frozenset([r]) for r in range(NRAY)]
KILL = np.array([killed_mask(s) for s in ES])     # NE x NW
# --------------- symmetry group (exact) -----------------
def gen_maps():
    def D3(v): return (v[0], v[1], mul(ZETA, v[2]))
    def D2(v): return (v[0], mul(W, v[1]), v[2])
    def P12(v): return (v[1], v[0], v[2])
    def K(v): return vconj(v)
    return [D3, D2, P12, K]

def ray_perm(g):
    perm = []
    for a in RAYS:
        ga = g(a)
        hits = [r for r in range(NRAY) if parallel(ga, RAYS[r])]
        assert len(hits) == 1
        perm.append(hits[0])
    # settings to settings
    for x in range(NSET):
        xs = set(RAYLAB[perm[r]][0] for r in range(NRAY) if RAYLAB[r][0] == x)
        assert len(xs) == 1
    return tuple(perm)

gens = [ray_perm(g) for g in gen_maps()]
group = {tuple(range(NRAY))}
frontier = list(group)
while frontier:
    new = []
    for p in frontier:
        for g in gens:
            q = tuple(g[p[r]] for r in range(NRAY))
            if q not in group:
                group.add(q); new.append(q)
    frontier = new
group = sorted(group)
log('symmetry group order', len(group))
# check S-family invariance
Sfam = set(ES)
for p in group:
    for s in ES:
        assert frozenset(p[r] for r in s) in Sfam
# word action
def word_perm(p):
    # new word: for each setting x, ray (x, w(x)) -> p -> (x', i'); w'(x') = i'
    lab = {r: RAYLAB[r] for r in range(NRAY)}
    rid = {RAYLAB[r]: r for r in range(NRAY)}
    newidx = np.zeros(NW, dtype=np.int64)
    W2 = np.zeros_like(WORDS)
    for x in range(NSET):
        for i in range(3):
            xp, ip = RAYLAB[p[rid[(x, i)]]]
            sel = WORDS[:, x] == i
            W2[sel, xp] = ip
    pw3 = 3 ** np.arange(NSET - 1, -1, -1)
    return (W2.astype(np.int64) * pw3).sum(axis=1)
WPERM = [word_perm(p) for p in group]

# --------------- geometry for the cone equality -----------------
def herm_components(H):
    return np.array([H[0, 0].real, H[1, 1].real, H[2, 2].real,
                     H[0, 1].real, H[0, 1].imag, H[0, 2].real, H[0, 2].imag, H[1, 2].real, H[1, 2].imag])
Lcomp = np.array([herm_components(np.outer(v, v.conj())) for v in vl])   # NL x 9
Bpl = []
for a in ra:
    # orthonormal basis of a^perp
    M = np.eye(3, dtype=complex) - np.outer(a, a.conj())
    U, s, Vh = np.linalg.svd(M)
    Bpl.append(U[:, :2])
def plane_basis_mats(B):
    b0, b1 = B[:, 0], B[:, 1]
    P = np.outer(b0, b0.conj()); Sm = np.outer(b1, b1.conj())
    X = np.outer(b0, b1.conj())
    Q = X + X.conj().T
    R = 1j * X - 1j * X.conj().T
    return [herm_components(P), herm_components(Sm), herm_components(Q), herm_components(R)]
Pcomp = [plane_basis_mats(B) for B in Bpl]   # per plane: 4 x 9 (p, s, q, r)
Icomp = herm_components(np.eye(3))

def cut_coeffs(u):
    u0, u1 = u
    x = np.conj(u0) * u1
    return np.array([abs(u0) ** 2, abs(u1) ** 2, 2 * x.real, -2 * x.imag])
init_dirs = []
for t in np.linspace(0, np.pi / 2, 5):
    for f in np.linspace(0, 2 * np.pi, 8, endpoint=False):
        init_dirs.append(np.array([np.cos(t), np.exp(1j * f) * np.sin(t)]))
CUTS = [[cut_coeffs(u) for u in init_dirs] for _ in range(NRAY)]

def exact_valid(useL, useP):
    """SDP feasibility of I in cone(selected lines) + sum PSD(a^perp) (cvxpy/Clarabel)."""
    import cvxpy as cp
    cons = []
    expr = 0
    if useL:
        c = cp.Variable(len(useL), nonneg=True)
        expr = expr + sum(c[k] * np.outer(vl[l], vl[l].conj()) for k, l in enumerate(useL))
    Ms = []
    for a in useP:
        M = cp.Variable((2, 2), hermitian=True)
        cons.append(M >> 0)
        expr = expr + Bpl[a] @ M @ Bpl[a].conj().T
        Ms.append(M)
    if not useL and not useP:
        return False, None
    cons.append(expr == np.eye(3))
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as e:
        return False, str(e)
    return prob.status in ('optimal', 'optimal_inaccurate'), prob.status

def price(y, time_limit=600):
    """max sum_w y_w [w in E(U)] over relaxed-valid U.  Returns (bestval, dualbound, U)."""
    sup = np.where(y > 1e-10)[0]
    nz = len(sup)
    # variable layout: u (NE) | c (NL) | M (4*NRAY) | z (nz)
    nU, nC, nM = NE, NL, 4 * NRAY
    off_c = nU; off_M = nU + nC; off_z = nU + nC + nM
    nv = off_z + nz
    rows = []; cols = []; vals = []; lb = []; ub = []
    r = 0
    # z_w + u_e <= 1 for w not killed by e
    Ksub = KILL[:, sup]
    for e in range(NE):
        miss = np.where(~Ksub[e])[0]
        for k in miss:
            rows += [r, r]; cols += [off_z + k, e]; vals += [1.0, 1.0]; lb.append(-np.inf); ub.append(1.0); r += 1
    # c_l <= u_l
    for l in range(NL):
        rows += [r, r]; cols += [off_c + l, l]; vals += [1.0, -1.0]; lb.append(-np.inf); ub.append(0.0); r += 1
    # plane linking: p <= u, s <= u, +-q <= u, +-r <= u
    for a in range(NRAY):
        for t, sg in [(0, 1), (1, 1), (2, 1), (2, -1), (3, 1), (3, -1)]:
            rows += [r, r]; cols += [off_M + 4 * a + t, NL + a]; vals += [sg, -1.0]; lb.append(-np.inf); ub.append(0.0); r += 1
        for cc in CUTS[a]:
            for t in range(4):
                rows.append(r); cols.append(off_M + 4 * a + t); vals.append(-cc[t])
            lb.append(-np.inf); ub.append(1e-12); r += 1
    # cone equality
    for k in range(9):
        for l in range(NL):
            if abs(Lcomp[l, k]) > 1e-14:
                rows.append(r); cols.append(off_c + l); vals.append(Lcomp[l, k])
        for a in range(NRAY):
            for t in range(4):
                if abs(Pcomp[a][t][k]) > 1e-14:
                    rows.append(r); cols.append(off_M + 4 * a + t); vals.append(Pcomp[a][t][k])
        lb.append(Icomp[k]); ub.append(Icomp[k]); r += 1
    A = coo_matrix((vals, (rows, cols)), shape=(r, nv)).tocsr()
    cobj = np.zeros(nv); cobj[off_z:] = -y[sup]
    integ = np.zeros(nv); integ[:NE] = 1
    lo = np.zeros(nv); hi = np.ones(nv)
    lo[off_M:off_z] = -1.0
    res = milp(cobj, constraints=[LinearConstraint(A, lb, ub)], integrality=integ, bounds=Bounds(lo, hi),
               options={'time_limit': time_limit, 'mip_rel_gap': 1e-7, 'disp': False})
    if res.x is None:
        return 0.0, None, None, None, res
    U = [e for e in range(NE) if res.x[e] > 0.5]
    Mv = res.x[off_M:off_z].reshape(NRAY, 4)
    db = -res.mip_dual_bound if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else None
    return -res.fun, db, U, Mv, res

def column_of(U):
    m = np.ones(NW, dtype=bool)
    for e in U:
        m &= KILL[e]
    return m

def orbit_cols(m):
    idx = np.where(m)[0]
    out = set()
    for wp in WPERM:
        out.add(tuple(sorted(wp[idx].tolist())))
    return out

def solve_master(colsets):
    cl = list(colsets)
    nc = len(cl)
    rr = []; cc = []
    for j, c in enumerate(cl):
        rr += list(c); cc += [j] * len(c)
    A = coo_matrix((np.ones(len(rr)), (rr, cc)), shape=(NW, nc)).tocsr()
    res = linprog(np.ones(nc), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
    y = -res.ineqlin.marginals
    return res.fun, np.maximum(y, 0), res.x, cl

if __name__ == '__main__':
    t0 = time.time()
    # initial columns: POVM A orbit + the 6 projective special-line bases' orbit
    us = [(ONE, neg(pw(W, k)), ZERO) for k in range(3)] + [(ZERO, ZERO, ONE)]
    SA = [frozenset(r for r in range(NRAY) if iszero(herm(RAYS[r], v))) for v in us]
    mA = excluded_mask(SA)
    colsets = set()
    colsets |= orbit_cols(mA)
    # bases
    orth = [[iszero(herm(lines[p], lines[q])) for q in range(NL)] for p in range(NL)]
    for p, q, rr in itertools.combinations(range(NL), 3):
        if orth[p][q] and orth[p][rr] and orth[q][rr]:
            m = column_of([p, q, rr])
            if m.any():
                colsets |= orbit_cols(m)
    log('initial columns', len(colsets))
    hist = []
    it = 0
    while True:
        it += 1
        val, y, x, cl = solve_master(colsets)
        best, db, U, Mv, res = price(y, time_limit=500)
        log('iter %d  master LP %.9f  ncols %d  |supp y| %d  pricing best %.9f  dualbound %s  U=%s  t=%.0fs' %
            (it, val, len(colsets), int((y > 1e-10).sum()), best, db, U, time.time() - t0))
        hist.append({'iter': it, 'lp': val, 'ncols': len(colsets), 'price_best': best, 'price_dualbound': db})
        if U is None:
            log('pricing failed', res.message); break
        if best <= 1 + 1e-7:
            log('CONVERGED: no column with weight > 1+1e-7 (MIP dual bound %s)' % db)
            break
        useL = [e for e in U if e < NL]; useP = [e - NL for e in U if e >= NL]
        ok, st = exact_valid(useL, useP)
        if not ok:
            # add tangent cuts where M_a is not PSD
            added = 0
            for a in useP:
                p, s, q, r = Mv[a]
                M = np.array([[p, q + 1j * r], [q - 1j * r, s]])
                ev, evec = np.linalg.eigh(M)
                if ev[0] < -1e-9:
                    CUTS[a].append(cut_coeffs(evec[:, 0])); added += 1
            log('   spurious (relaxation) solution, SDP status %s; added %d cuts' % (st, added))
            if added == 0:
                log('   WARNING: invalid U without PSD violation; adding column anyway would be unsafe -> stop')
                break
            continue
        m = column_of(U)
        new = orbit_cols(m)
        colsets |= new
        if time.time() - t0 > 1900:
            log('time cap reached'); break
    json.dump({'history': hist, 'final_lp': val, 'y': y.tolist(), 'x_support': int((x > 1e-9).sum()),
               'ncols': len(colsets), 'group_order': len(group)}, open('cg_indep.json', 'w'))
    # save dual support summary
    ys = y[y > 1e-10]
    log('dual: sum %.9f, support %d, distinct values %s' % (y.sum(), len(ys), sorted(set(np.round(ys, 9).tolist()))[:20]))
