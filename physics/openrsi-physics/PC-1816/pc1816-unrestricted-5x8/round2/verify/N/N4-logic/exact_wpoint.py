#!/usr/bin/env python3
"""Attempt an EXACT certificate that a rational diagonal G0 lies in W for an E57
configuration: for every word w, G0 = sum_v c_v v v^dag with c_v >= 0 rational
and every v a Z[omega]^3 vector orthogonal (Hermitian) to some ray of w
(v = conj(a_x) x conj(b), b a library ray), so each term lies in PSD(a_x^perp)
and G0 is in sum_x PSD(a_x^perp) for every word, i.e. every single word is
excludable at G0 (G0 in W).
Step 1 (float): HiGHS LP per word over the candidate vectors.
Step 2 (exact): on the LP support, solve the rational linear system exactly
(coordinates: Q(omega) entries written on the basis {1, omega}) and check c >= 0.
Usage: python exact_wpoint.py 1,4,11,12,16,17 47/200,153/400,153/400 out.json"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import linprog  # noqa: E402

sys.dont_write_bytecode = True
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate')
import verify_wempty as VW  # noqa: E402  (exact E57 library in Q(omega), same order as library_sweep)

OM = np.exp(2j * np.pi / 3)


def qc(x):
    return complex(float(x.p) + float(x.q) * OM)


def coords(M):
    """Hermitian 3x3 over Q(omega) -> 9 rationals: diag p's (q must be 0), offdiag (p, q) for 01, 02, 12."""
    out = []
    for i in range(3):
        assert M[i][i].q == 0
        out.append(M[i][i].p)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        out.extend([M[i][j].p, M[i][j].q])
    return out


def outer(v):
    return [[v[i] * v[j].conj() for j in range(3)] for i in range(3)]


def solve_exact(A, b):
    """Solve A c = b exactly (A: list of rows of Fractions, n x k), return one solution or None."""
    n, k = len(A), len(A[0])
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    piv = []
    r = 0
    for c in range(k):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == n:
            break
    for i in range(r, n):
        if M[i][k] != 0:
            return None
    sol = [Fraction(0)] * k
    for i, c in enumerate(piv):
        sol[c] = M[i][k]
    return sol


def main():
    idx = [int(t) for t in sys.argv[1].split(',')]
    g = [Fraction(t) for t in sys.argv[2].split(',')]
    assert sum(g) == 1
    rays, bases = VW.library('e57')
    al = [[rays[k] for k in bases[b]] for b in idx]
    m = len(al)
    zero = rays[0][0].zero_like()
    # candidate vectors in a^perp for each Alice ray a
    cand = {}
    for x in range(m):
        for o in range(3):
            a = al[x][o]
            ac = [t.conj() for t in a]
            vs = []
            for b in rays:
                v = VW.cross(ac, [t.conj() for t in b])
                if all(t.iszero() for t in v):
                    continue
                if any(VW.proportional(v, u) for u in vs):
                    continue
                assert VW.herm(a, v).iszero()
                vs.append(v)
            cand[(x, o)] = vs
    G0c = [g[0], g[1], g[2], 0, 0, 0, 0, 0, 0]
    t0 = time.time()
    n_ok = 0
    fails = []
    exact_fail = []
    for w in itertools.product(range(3), repeat=m):
        V = []
        for x in range(m):
            for v in cand[(x, w[x])]:
                if not any(VW.proportional(v, u) for u in V):
                    V.append(v)
        C = [coords(outer(v)) for v in V]
        A = np.array([[float(c[i]) for c in C] for i in range(9)])
        bvec = np.array([float(t) for t in G0c])
        lp = linprog(np.zeros(len(V)), A_eq=A, b_eq=bvec, bounds=[(0, None)] * len(V), method='highs')
        if lp.status != 0:
            fails.append(list(w))
            continue
        sup = [i for i, c in enumerate(lp.x) if c > 1e-9]
        Ae = [[C[i][r] for i in sup] for r in range(9)]
        sol = solve_exact(Ae, G0c)
        if sol is None or any(s < 0 for s in sol):
            exact_fail.append(list(w))
            continue
        # exact recheck of the identity
        S = [[zero for _ in range(3)] for _ in range(3)]
        for cval, i in zip(sol, sup):
            O = outer(V[i])
            for r in range(3):
                for c in range(3):
                    S[r][c] = S[r][c] + O[r][c] * VW.Q(cval, 0, True)
        assert coords(S) == G0c
        n_ok += 1
    res = {'lib': 'e57', 'idx': idx, 'G0_diag': [str(t) for t in g], 'n_words': 3 ** m, 'n_exact_ok': n_ok,
           'lp_infeasible_words': fails[:50], 'n_lp_infeasible': len(fails),
           'exact_projection_failed_words': exact_fail[:50], 'n_exact_failed': len(exact_fail),
           'time': round(time.time() - t0, 1)}
    json.dump(res, open(sys.argv[3], 'w'), indent=1)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
