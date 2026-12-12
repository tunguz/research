#!/usr/bin/env python3
"""Exact membership of I/3 and diag(3,3,4)/10 in W, in exact Q(omega) arithmetic.
Q(omega) = {p + q s : p, q rational}, s = sqrt(3) i, s^2 = -3.  All rays, perp bases and
decompositions live in Q(omega); Hermitian matrices get 9 rational coordinates.
For each word-orbit representative under the 72-element group (which fixes both points):
  * the single tight orbit (w0 at I/3, w1 = (2,0,0,1,1,2,2) at d334) gets an exact
    decomposition on the kernel directions of the exact dual certificate (Z1 resp. Z2);
  * every other representative: floating max-margin decomposition (CVXPY/Clarabel), rounded
    to rationals, residual corrected exactly through a rational 9x9 subsystem, then every
    2x2 block checked PSD exactly (q1 >= 0, q2 >= 0, q1 q2 - q3^2 - 3 q4^2 >= 0).
G in K(w) for the representatives and G = h(G) for all h give G in K(w) for all 2187 words."""
import json, os, sys, itertools
from fractions import Fraction as Fr
import numpy as np
import cvxpy as cp
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import WORDS, NW, orbit_reps


class Q:
    __slots__ = ('p', 'q')

    def __init__(self, p, q=0):
        self.p = Fr(p); self.q = Fr(q)

    def __add__(s, o): o = o if isinstance(o, Q) else Q(o); return Q(s.p + o.p, s.q + o.q)
    __radd__ = __add__

    def __sub__(s, o): o = o if isinstance(o, Q) else Q(o); return Q(s.p - o.p, s.q - o.q)

    def __neg__(s): return Q(-s.p, -s.q)

    def __mul__(s, o):
        o = o if isinstance(o, Q) else Q(o)
        return Q(s.p * o.p - 3 * s.q * o.q, s.p * o.q + s.q * o.p)
    __rmul__ = __mul__

    def conj(s): return Q(s.p, -s.q)

    def iszero(s): return s.p == 0 and s.q == 0

    def __complex__(s): return complex(float(s.p), float(s.q) * np.sqrt(3))


OM = Q(Fr(-1, 2), Fr(1, 2))      # omega
ZE = Q(Fr(1, 2), Fr(1, 2))       # zeta = e^{i pi/3}


def qpow(x, n):
    r = Q(1)
    for _ in range(n % 6 if x is ZE else n):
        r = r * x
    return r


def ray(x, o):
    if x == 0:
        return [Q(1 if i == o else 0) for i in range(3)]
    b = x - 1
    u = [Q(1), qpow(OM, o % 3), qpow(ZE, b) * qpow(OM, (2 * o) % 3)]
    return [c.conj() for c in u]


def perp(a):
    a1, a2, a3 = a
    if not a1.iszero():
        return [[a2.conj(), a3.conj()], [-a1.conj(), Q(0)], [Q(0), -a1.conj()]]   # 3x2 (rows)
    return [[Q(1), Q(0)], [Q(0), Q(1)], [Q(0), Q(0)]] if a2.iszero() else [[Q(1), Q(0)], [Q(0), a3.conj()], [Q(0), -a2.conj()]]


def mat_VQVh(V, Qm):
    # V 3x2, Qm 2x2 (Q entries) -> 3x3
    A = [[sum((V[i][k] * Qm[k][l] for k in range(2)), Q(0)) for l in range(2)] for i in range(3)]
    return [[sum((A[i][l] * V[j][l].conj() for l in range(2)), Q(0)) for j in range(3)] for i in range(3)]


IU = [(0, 1), (0, 2), (1, 2)]


def coords(H):
    for i in range(3):
        assert H[i][i].q == 0
    v = [H[0][0].p, H[1][1].p, H[2][2].p]
    for i, j in IU:
        assert H[j][i].p == H[i][j].p and H[j][i].q == -H[i][j].q
        v += [H[i][j].p, H[i][j].q]
    return v


def herm_from_q(q1, q2, q3, q4):
    return [[Q(q1), Q(q3, q4)], [Q(q3, -q4), Q(q2)]]


def block_matrix(V):
    """Rational 9x4 matrix of (q1,q2,q3,q4) -> coords(V Q V^*)."""
    cols = []
    for e in np.eye(4, dtype=int):
        cols.append(coords(mat_VQVh(V, herm_from_q(*[Fr(int(c)) for c in e]))))
    return [[cols[c][r] for c in range(4)] for r in range(9)]


def to_complex_V(V):
    return np.array([[complex(c) for c in row] for row in V])


def solve_exact(A, b):
    M = sp.Matrix(A); bb = sp.Matrix(b)
    return M.LUsolve(bb)


def decompose(word, Gc, Gcoords):
    rays = [ray(x, o) for x, o in enumerate(word)]
    Vs = [perp(a) for a in rays]
    for a, V in zip(rays, Vs):
        for k in range(2):
            assert sum((a[i].conj() * V[i][k] for i in range(3)), Q(0)).iszero()
    blocks = [block_matrix(V) for V in Vs]
    Mbig = [[blocks[x][r][c] for x in range(7) for c in range(4)] for r in range(9)]
    # floating max-margin decomposition in the same coordinates
    Mf = np.array([[float(c) for c in row] for row in Mbig])
    qv = cp.Variable(28); s = cp.Variable()
    cons = [Mf @ qv == np.array([float(c) for c in Gcoords])]
    for x in range(7):
        q1, q2, q3, q4 = qv[4 * x], qv[4 * x + 1], qv[4 * x + 2], qv[4 * x + 3]
        # [[q1-s, q3 + q4 sqrt3 i],[., q2-s]] >= 0  <=>  SOC
        cons.append(cp.SOC(q1 + q2 - 2 * s, cp.hstack([q1 - q2, 2 * q3, 2 * np.sqrt(3) * q4])))
    pr = cp.Problem(cp.Maximize(s), cons + [s <= 10])
    pr.solve(solver=cp.CLARABEL)
    qf = qv.value
    qr = [Fr(float(c)).limit_denominator(10 ** 9) for c in qf]
    res = [Gcoords[r] - sum((Mbig[r][c] * qr[c] for c in range(28)), Fr(0)) for r in range(9)]
    # choose 9 independent columns (numerical pivoting), solve exactly
    _, _, piv = __import__('scipy.linalg', fromlist=['qr']).qr(Mf, pivoting=True)
    cols = list(piv[:9])
    sub = [[Mbig[r][c] for c in cols] for r in range(9)]
    d = solve_exact(sub, res)
    for k, c in enumerate(cols):
        qr[c] += Fr(int(sp.fraction(d[k])[0]), int(sp.fraction(d[k])[1]))
    # exact checks
    tot = [sum((Mbig[r][c] * qr[c] for c in range(28)), Fr(0)) for r in range(9)]
    exact_sum = all(tot[r] == Gcoords[r] for r in range(9))
    psd = True; minmargin = None
    for x in range(7):
        q1, q2, q3, q4 = qr[4 * x: 4 * x + 4]
        det = q1 * q2 - q3 * q3 - 3 * q4 * q4
        psd &= (q1 >= 0 and q2 >= 0 and det >= 0)
        minmargin = det if minmargin is None else min(minmargin, det)
    return exact_sum, psd, float(s.value), float(minmargin)


def tight_decompose(word, Z, Gcoords):
    """Decomposition on the kernel directions of the certificate Z (Q(omega) 3x3)."""
    rays = [ray(x, o) for x, o in enumerate(word)]
    gens = []
    for a in rays:
        V = perp(a)
        C = [[sum((V[i][k].conj() * Z[i][j] * V[j][l] for i in range(3) for j in range(3)), Q(0)) for l in range(2)] for k in range(2)]
        det = C[0][0] * C[1][1] - C[0][1] * C[1][0]
        assert det.iszero(), 'compression not singular'
        kv = [-C[0][1], C[0][0]] if not C[0][0].iszero() else [C[1][1], -C[1][0]]
        if all(c.iszero() for c in kv):
            kv = [Q(1), Q(0)]
        k = [sum((V[i][m] * kv[m] for m in range(2)), Q(0)) for i in range(3)]
        P = [[k[i] * k[j].conj() for j in range(3)] for i in range(3)]
        gens.append(coords(P))
    A = sp.Matrix([[sp.Rational(gens[g][r].numerator, gens[g][r].denominator) for g in range(7)] for r in range(9)])
    b = sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in Gcoords])
    sol, params = A.gauss_jordan_solve(b)
    if params.shape[0] > 0:
        # non-unique: numerical LP for an interior nonnegative solution, rounded, then
        # corrected exactly onto the affine solution set through pivot columns
        from scipy.optimize import linprog
        Af = np.array(A.tolist(), dtype=float); bf = np.array(b.tolist(), dtype=float).ravel()
        n = Af.shape[1]
        c = np.zeros(n + 1); c[-1] = -1
        Aeq = np.hstack([Af, np.zeros((9, 1))])
        Aub = np.hstack([-np.eye(n), np.ones((n, 1))])
        lp = linprog(c, A_ub=Aub, b_ub=np.zeros(n), A_eq=Aeq, b_eq=bf, bounds=[(None, None)] * (n + 1), method='highs')
        beta = [sp.Rational(Fr(float(v)).limit_denominator(10 ** 9).numerator, Fr(float(v)).limit_denominator(10 ** 9).denominator) for v in lp.x[:n]]
        betaM = sp.Matrix(beta)
        r = b - A * betaM
        rref, pivots = A.rref()
        sub = A[:, list(pivots)]
        dsol = (sub.T * sub).LUsolve(sub.T * r)
        for k, pc in enumerate(pivots):
            betaM[pc] += dsol[k]
        sol = betaM
    ok = all(c >= 0 for c in sol) and (A * sol - b) == sp.zeros(9, 1)
    return bool(ok), [str(c) for c in sol]


def main():
    from vcommon import enumerate_symmetries, act_G
    perms_all = np.load(os.path.join(HERE, 'word_perms.npy'))
    syms = enumerate_symmetries(6)
    Z1 = [[Q(-1), Q(-1), Q(0)], [Q(-1), Q(0), Q(0)], [Q(0), Q(0), Q(1)]]
    Z2 = [[Q(0), Q(0), Q(-3, -1)], [Q(0), Q(4), Q(0)], [Q(-3, 1), Q(0), Q(-3)]]
    Z3 = [[Q(-3), Q(0), Q(-3, -1)], [Q(0), Q(4), Q(0)], [Q(-3, 1), Q(0), Q(0)]]
    points = {'I3': (np.eye(3) / 3, [Fr(1, 3)] * 3 + [Fr(0)] * 6, [((0, 0, 0, 0, 0, 0, 0), Z1)]),
              'd334': (np.diag([.3, .3, .4]), [Fr(3, 10), Fr(3, 10), Fr(2, 5)] + [Fr(0)] * 6, [((2, 0, 0, 1, 1, 2, 2), Z2)]),
              'X10': (np.diag([4, 3, 4]) / 11, [Fr(4, 11), Fr(3, 11), Fr(4, 11)] + [Fr(0)] * 6,
                      [((2, 0, 0, 1, 1, 2, 2), Z2), ((0, 0, 0, 1, 1, 2, 2), Z3), ((0, 0, 0, 0, 0, 0, 0), Z1)])}
    out = {}
    for nm, (Gf, Gc, tights) in points.items():
        idx = [k for k, sy in enumerate(syms) if np.linalg.norm(act_G(sy, Gf.astype(complex)) - Gf) < 1e-12]
        perms = [perms_all[k] for k in idx]
        reps, sizes = orbit_reps(perms)
        tmap = {}
        for tw, Z in tights:
            ti = WORDS.index(tw)
            for p in perms:
                tmap[int(p[ti])] = (tw, Z)
        recs = []
        allok = True
        for w, sz in zip(reps, sizes):
            if w in tmap:
                tw, Z = tmap[w]
                ok, sol = tight_decompose(tw, Z, Gc)
                recs.append({'rep': WORDS[w], 'orbit_size': sz, 'method': 'tight-kernel', 'word_used': tw, 'ok': ok, 'coeffs': sol})
            else:
                es, psd, marg, mm = decompose(WORDS[w], None, Gc)
                ok = es and psd
                recs.append({'rep': WORDS[w], 'orbit_size': sz, 'method': 'rounded+corrected', 'exact_sum': es, 'psd': psd,
                             'float_margin': marg, 'min_exact_det': mm, 'ok': ok})
            allok &= recs[-1]['ok']
            if recs[-1]['method'] == 'tight-kernel' or not recs[-1]['ok']:
                print(nm, recs[-1]['rep'], recs[-1]['method'], recs[-1]['ok'], flush=True)
        out[nm] = {'stabiliser_order': len(idx), 'all_reps_exact_member': bool(allok), 'n_reps': len(reps),
                   'words_covered': int(sum(sizes)), 'min_float_margin_nontight': min([r['float_margin'] for r in recs if 'float_margin' in r]),
                   'records': recs}
        print(nm, 'stab', len(idx), 'reps', len(reps), 'ALL EXACT:', allok, 'words covered', sum(sizes),
              'min float margin (non-tight)', out[nm]['min_float_margin_nontight'], flush=True)
        json.dump(out, open(os.path.join(HERE, 'exact_membership.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
