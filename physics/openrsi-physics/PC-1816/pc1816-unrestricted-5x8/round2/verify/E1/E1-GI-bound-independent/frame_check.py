#!/usr/bin/env python3
"""Model-level consistency check: Bob POVMs of the form {c_i a_i a_i^dag} with four
Alice rays a_i from four different bases summing to I (weighted tight frames).
Each excludes the 2^4*3^2 = 144 words avoiding a_i in basis x_i.  The claimed
bound requires that each such excluded set has weight <= 24 on the P435 test set,
and that its words are pairwise compatible etc.  Frame feasibility: exact LP over
the rationals is not needed; we find c by scipy LP and then verify the identity
exactly in Z[zeta] after rationalizing (c_i are small rationals)."""
import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zgeom import rays_from_exponents, zmul, zconj  # noqa

SRC = os.path.join(HERE, '..', '..', '..', 'e57', 'unresolved')
z = np.exp(1j * np.pi / 3)


def main():
    d = json.load(open(os.path.join(SRC, 'cert_P435.json')))
    R = rays_from_exponents(d['bases'])
    Rn = [np.array([a + b * z for (a, b) in v]) for v in R]
    words = [tuple(w) for w in d['test_set']]
    wt = dict(zip(words, d['weights']))
    allwords = list(itertools.product(range(3), repeat=6))
    found = []
    maxw = 0
    for xs in itertools.combinations(range(6), 4):
        for os_ in itertools.product(range(3), repeat=4):
            idx = [3 * x + o for x, o in zip(xs, os_)]
            A = np.array([np.outer(Rn[i], Rn[i].conj()).flatten() for i in idx]).T  # 9 x 4
            Aeq = np.vstack([A.real, A.imag])
            beq = np.concatenate([np.eye(3).flatten(), np.zeros(9)])
            res = linprog(np.zeros(4), A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * 4, method='highs')
            if res.status != 0:
                continue
            c = [Fraction(t).limit_denominator(1000) for t in res.x]
            # exact check: sum c_i a_i a_i^dag == I (entries of a_i a_i^dag in Z[zeta]; |a|^2 = 3)
            ok = True
            for r in range(3):
                for s in range(3):
                    re = Fraction(0)
                    im_coef = Fraction(0)
                    for ci, i in zip(c, idx):
                        e = zmul(R[i][r], zconj(R[i][s]))   # a_r conj(a_s) = A + B zeta
                        re += ci * (e[0] + Fraction(e[1], 2))
                        im_coef += ci * e[1]
                    if im_coef != 0 or re != (1 if r == s else 0):
                        ok = False
            if not ok:
                continue
            excl = [w for w in allwords if all(w[x] != o for x, o in zip(xs, os_))]
            wsum = sum(wt.get(w, 0) for w in excl)
            maxw = max(maxw, wsum)
            found.append({'bases': list(xs), 'outcomes': list(os_), 'c': [str(t) for t in c],
                          'n_excluded': len(excl), 'weight_on_P435_set': wsum})
    out = {'n_exact_tight_frame_povms': len(found), 'max_weight_on_P435_set': maxw,
           'all_excluded_144': all(f['n_excluded'] == 144 for f in found),
           'examples': found[:5]}
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(HERE, 'res_frame_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
