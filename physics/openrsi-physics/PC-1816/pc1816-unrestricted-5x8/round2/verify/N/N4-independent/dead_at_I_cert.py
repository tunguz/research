#!/usr/bin/env python3
"""Verifier N4: my own EXACT certificate that E57 [1,4,11,12,16,17] is dead at G = I
(some word is excludable by no Bob POVM at the maximally entangled state):
for a word w, a Hermitian H with entries in Q(i), H PSD on a^perp for every ray a of w
(checked exactly in Q(sqrt3)(i) via exact_check.psd_all_minors(P H P)) and tr H < 0.
Then tr(I H) < 0 while any exclusion of w at G = I would force tr(I H) >= 0.
H is found by an SDP (Clarabel via CVXPY) and rounded to denominator 10^4."""
import itertools
import json
import os
import sys
from fractions import Fraction as F

import numpy as np
import cvxpy as cp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exact_check as E
from wshape import perp_basis

LIB, IDX = 'e57', [1, 4, 11, 12, 16, 17]


def main():
    rays, bases = E.library(LIB)
    al_ex = [[rays[k] for k in bases[b]] for b in IDX]
    al = [[np.array([E.cfloat(x) for x in r]) for r in B] for B in al_ex]
    m = len(IDX)
    out = []
    for w in itertools.product(range(3), repeat=m):
        H = cp.Variable((3, 3), hermitian=True)
        t = cp.Variable()
        cons = [cp.real(cp.trace(H)) == -1, cp.norm(H, "fro") <= 10]
        for x in range(m):
            U = perp_basis(al[x][w[x]])
            cons.append(U.conj().T @ H @ U - t * np.eye(2) >> 0)
        prob = cp.Problem(cp.Maximize(t), cons)
        prob.solve(solver=cp.CLARABEL)
        if prob.status not in ('optimal', 'optimal_inaccurate') or t.value is None or t.value < 1e-3:
            continue
        Hn = H.value
        D = 10 ** 4
        Hq = [[None] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                z = Hn[i, j] if i <= j else np.conj(Hn[j, i])
                re = F(round(z.real * D), D)
                im = F(round(z.imag * D), D) if i != j else F(0)
                Hq[i][j] = ((re, F(0)), (im, F(0)))
        ok = True
        for x in range(m):
            P = E.proj_perp(al_ex[x][w[x]])
            M = E.matmul(E.matmul(P, Hq), P)
            ok = ok and E.psd_all_minors(M)
        tr = E.cadd(E.cadd(Hq[0][0], Hq[1][1]), Hq[2][2])
        ok = ok and E.is_real(tr) and E.rsign(tr[0]) < 0
        out.append({'word': list(w), 'sdp_margin': float(t.value), 'exact_ok': bool(ok),
                    'trace': str(tr[0][0]),
                    'H': [[[str(Hq[i][j][0][0]), str(Hq[i][j][1][0])] for j in range(3)] for i in range(3)]})
        print(w, 'margin %.4f' % t.value, 'exact certificate ok' if ok else 'ROUNDING FAILED', flush=True)
    json.dump({'lib': LIB, 'idx': IDX, 'G': 'I (maximally entangled)',
               'n_words_tested': 3 ** m, 'n_dead_words_exact': sum(r['exact_ok'] for r in out),
               'certificates': out}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                       'dead_at_I_e57_1-4-11-12-16-17.json'), 'w'), indent=1)
    print('exact dead words at I:', sum(r['exact_ok'] for r in out))


if __name__ == '__main__':
    main()
