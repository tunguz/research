#!/usr/bin/env python3
"""Generate an exact W-membership certificate for E57 [1,4,11,12,16,17] at
G0 = diag(47/200, 153/400, 153/400): for every word, a list of (x, P) with P a
3x3 Hermitian matrix over Q(omega) (entries [p, q] = p + q*omega), P >= 0,
P a_x = 0, and sum P = G0.  Uses exact_wpoint.py (special-line LP, 697 words) and
exact_wpoint2.py (rounded SDP + exact projection, 32 words) logic.
Output: wpoint_cert_e57_1-4-11-12-16-17.json (checked by check_wpoint_cert.py)."""
import itertools
import json
import os
import sys
from fractions import Fraction

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import cvxpy as cp  # noqa: E402
from scipy.optimize import linprog  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate')
sys.path.insert(0, HERE)
import verify_wempty as VW  # noqa: E402
from exact_wpoint import coords, solve_exact, outer  # noqa: E402

OM = np.exp(2j * np.pi / 3)
S3 = np.sqrt(3) / 2
IDX = [1, 4, 11, 12, 16, 17]
G = [Fraction(47, 200), Fraction(153, 400), Fraction(153, 400)]


def qc(x):
    return complex(float(x.p) + float(x.q) * OM)


def Qe(p, q=0):
    return VW.Q(p, q, True)


def scal(M, c):
    return [[M[i][j] * Qe(c) for j in range(3)] for i in range(3)]


def addm(A, B):
    return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]


def ser(M):
    return [[[str(M[i][j].p), str(M[i][j].q)] for j in range(3)] for i in range(3)]


def main():
    rays, bases = VW.library('e57')
    al = [[rays[k] for k in bases[b]] for b in IDX]
    m = len(al)
    G0c = [G[0], G[1], G[2], 0, 0, 0, 0, 0, 0]
    G0 = np.diag([float(t) for t in G]).astype(complex)
    zero3 = [[Qe(0) for _ in range(3)] for _ in range(3)]
    cand = {}
    for x in range(m):
        for o in range(3):
            a = al[x][o]
            ac = [t.conj() for t in a]
            vs = []
            for b in rays:
                v = VW.cross(ac, [t.conj() for t in b])
                if all(t.iszero() for t in v) or any(VW.proportional(v, u) for u in vs):
                    continue
                vs.append(v)
            cand[(x, o)] = vs
    U = {(x, o): VW.plane(al[x][o]) for x in range(m) for o in range(3)}
    cert = []
    nlp = nsdp = 0
    for w in itertools.product(range(3), repeat=m):
        # method 1: special-line LP
        V, owner = [], []
        for x in range(m):
            for v in cand[(x, w[x])]:
                if not any(VW.proportional(v, u) for u in V):
                    V.append(v)
                    owner.append(x)
        C = [coords(outer(v)) for v in V]
        A = np.array([[float(c[i]) for c in C] for i in range(9)])
        lp = linprog(np.zeros(len(V)), A_eq=A, b_eq=np.array([float(t) for t in G0c]), bounds=[(0, None)] * len(V), method='highs')
        terms = None
        if lp.status == 0:
            sup = [i for i, c in enumerate(lp.x) if c > 1e-9]
            sol = solve_exact([[C[i][r] for i in sup] for r in range(9)], G0c)
            if sol is not None and all(s >= 0 for s in sol):
                Ps = {}
                for cval, i in zip(sol, sup):
                    if cval == 0:
                        continue
                    x = owner[i]
                    Ps[x] = addm(Ps.get(x, zero3), scal(outer(V[i]), cval))
                terms = [[x, ser(P)] for x, P in sorted(Ps.items())]
                nlp += 1
        if terms is None:
            # method 2: rounded SDP + exact projection
            Uf = [np.array([[qc(t) for t in U[(x, w[x])][0]], [qc(t) for t in U[(x, w[x])][1]]]).T for x in range(m)]
            Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(m)]
            s = cp.Variable()
            sc = [np.linalg.norm(Uf[x]) ** 2 for x in range(m)]
            pr = cp.Problem(cp.Maximize(s), [sum(Uf[x] @ Ys[x] @ Uf[x].conj().T for x in range(m)) == G0, s <= 1]
                            + [Ys[x] * sc[x] - s * np.eye(2) >> 0 for x in range(m)])
            pr.solve(solver=cp.CLARABEL)
            par = []
            for x in range(m):
                Y = Ys[x].value
                q = Y[0, 1].imag / S3
                p = Y[0, 1].real + q / 2
                par.extend([Fraction(float(Y[0, 0].real)).limit_denominator(10 ** 9), Fraction(float(Y[1, 1].real)).limit_denominator(10 ** 9),
                            Fraction(float(p)).limit_denominator(10 ** 9), Fraction(float(q)).limit_denominator(10 ** 9)])
            mats = []
            for x in range(m):
                u1, u2 = U[(x, w[x])]
                row = []
                for (y11, y22, y12) in ((Qe(1), Qe(0), Qe(0)), (Qe(0), Qe(1), Qe(0)), (Qe(0), Qe(0), Qe(1, 0)), (Qe(0), Qe(0), Qe(0, 1))):
                    Y = [[y11, y12], [y12.conj(), y22]]
                    Uc = [u1, u2]
                    M = [[sum((Uc[a][i] * Y[a][b] * Uc[b][j].conj() for a in range(2) for b in range(2)), Qe(0)) for j in range(3)] for i in range(3)]
                    row.append(M)
                mats.append(row)
            cols = [coords(M) for x in range(m) for M in mats[x]]
            Am = [[cols[c][r] for c in range(4 * m)] for r in range(9)]
            res = [G0c[i] - sum(Am[i][c] * par[c] for c in range(4 * m)) for i in range(9)]
            d = solve_exact(Am, res)
            par = [a + b for a, b in zip(par, d)]
            terms = []
            for x in range(m):
                P = zero3
                for k in range(4):
                    P = addm(P, scal(mats[x][k], par[4 * x + k]))
                terms.append([x, ser(P)])
            nsdp += 1
        cert.append({'word': list(w), 'terms': terms})
    out = {'lib': 'e57', 'idx': IDX, 'G0_diag': [str(t) for t in G], 'field': 'Q(omega), [p, q] = p + q*omega',
           'convention': 'steered rays = library vectors of search/library_sweep.py (e57), bases in its order',
           'n_lp_words': nlp, 'n_sdp_words': nsdp, 'words': cert}
    json.dump(out, open(os.path.join(HERE, 'wpoint_cert_e57_1-4-11-12-16-17.json'), 'w'))
    print('words', len(cert), 'lp', nlp, 'sdp', nsdp)


if __name__ == '__main__':
    main()
