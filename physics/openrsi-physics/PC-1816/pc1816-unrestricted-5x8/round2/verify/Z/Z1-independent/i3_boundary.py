#!/usr/bin/env python3
"""EXACT: the four words that sit on the boundary of their cones at G = I/3
(0202020, 0020202, 2202020, 2020202; found by wcheck.py, max-margin s* ~ 1e-13)
are nevertheless excludable at I/3, by explicit singular decompositions
(derived by hand from the 3-fold phase symmetry, verified here exactly):
  words starting with 0:  I/3 = (1/3) e2 e2^dag + sum_{3 rays a with |a0|=|a1|} (1/9) u u^dag,
                          u = (1, -conj(a0/a1), 0)  (u perp a);   e2 perp e0.
  words starting with 2:  I/3 = (1/3) e0 e0^dag + sum_{3 rays a with |a1|=|a2|, |a0|^2=13} (1/9) u u^dag,
                          u = (0, 1, -conj(a1/a2));               e0 perp e2.
Each term is rank one on the plane of a ray of the word, so the word is
excludable at I/3.  Together with the 2183 rounding certificates of
wexact.py at 'lmin' (= I/3 exactly) this proves I/3 in W exactly.
"""
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_check as X  # noqa: E402


def qdiv(x, y):
    n = X.real(X.mul(y, X.cj(y)))
    return X.divr(X.mul(x, X.cj(y)), n)


def main():
    cert = json.load(open(X.CERTS['pointsG']))
    cols = [[(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    bases, _, _ = X.build_config(cols, (1, 3))
    I3 = [[(Fr(1, 3), Fr(0)) if i == j else X.ZERO for j in range(3)] for i in range(3)]
    out = {}
    for ws in ['0202020', '0020202', '2202020', '2020202']:
        w = [int(c) for c in ws]
        rays = [bases[x][o] for x, o in enumerate(w)]
        nrm = [[X.real(X.mul(t, X.cj(t))) for t in a] for a in rays]
        terms = []          # (weight, vector, index of ray it is perpendicular to)
        if w[0] == 0:
            terms.append((Fr(1, 3), [X.ZERO, X.ZERO, X.ONE], 0))
            sel = [x for x in range(1, 7) if nrm[x][0] == nrm[x][1] == 4]
            for x in sel:
                a = rays[x]
                terms.append((Fr(1, 9), [X.ONE, X.neg(X.cj(qdiv(a[0], a[1]))), X.ZERO], x))
        else:
            terms.append((Fr(1, 3), [X.ONE, X.ZERO, X.ZERO], 0))
            sel = [x for x in range(1, 7) if nrm[x][1] == nrm[x][2] == 4 and nrm[x][0] == 13]
            for x in sel:
                a = rays[x]
                terms.append((Fr(1, 9), [X.ZERO, X.ONE, X.neg(X.cj(qdiv(a[1], a[2])))], x))
        perp_ok = all(X.isz(X.dot(u, rays[x])) for _, u, x in terms)
        S = [[X.ZERO] * 3 for _ in range(3)]
        for wt, u, x in terms:
            for i in range(3):
                for j in range(3):
                    S[i][j] = X.add(S[i][j], X.mul((wt, Fr(0)), X.mul(u[i], X.cj(u[j]))))
        ok = perp_ok and S == I3 and len(sel) == 3 and all(wt > 0 for wt, _, _ in terms)
        out[ws] = {'rays_used': [x for _, _, x in terms], 'perp_ok': perp_ok, 'sum_equals_I3': S == I3, 'ok': ok}
        print(ws, 'rays used', [x for _, _, x in terms], 'perp', perp_ok, 'sum == I/3', S == I3, '->', 'EXCLUDABLE at I/3 (exact)' if ok else 'FAILED')
    json.dump(out, open(os.path.join(HERE, 'i3_boundary.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
