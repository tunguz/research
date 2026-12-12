#!/usr/bin/env python3
"""EXACT decompositions on the boundary face for the alternating words
0202020, 0020202 (rays e0 + three col0 copies) and 2202020, 2020202
(rays e2 + three col2 copies), at every point of pointsG_target.json where
the rounding method of wexact.py failed for them.
  words starting with 0: G = G22 e2 e2^dag + sum_x t_x u_x u_x^dag, u_x = (1, -conj(a0/a1), 0)
  words starting with 2: G = G00 e0 e0^dag + sum_x t_x u_x u_x^dag, u_x = (0, 1, -conj(a1/a2))
t_x rational, solved exactly (9 x 3 system), required >= 0.  Every term is
PSD on the plane of a ray of the word, so the word is excludable at G.
Combined with wexact_<label>.json this decides G in W exactly.
"""
import glob
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_check as X  # noqa: E402
import wexact as WE  # noqa: E402
from i3_boundary import qdiv  # noqa: E402


def outer(u):
    return [[X.mul(u[i], X.cj(u[j])) for j in range(3)] for i in range(3)]


def main():
    cert = json.load(open(X.CERTS['pointsG']))
    cols = [[(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    bases, _, _ = X.build_config(cols, (1, 3))
    out = {}
    for P in cert['points']:
        lab = P['label']
        f = os.path.join(HERE, 'wexact_%s.json' % lab.replace('(', '_').replace(')', '').replace(',', '_'))
        if not os.path.exists(f):
            out[lab] = {'status': 'no wexact file'}
            continue
        wx = json.load(open(f))
        G = X.parse_mat(P['G'])
        res = {}
        for ws in wx['failed_words']:
            w = [int(c) for c in ws]
            rays = [bases[x][o] for x, o in enumerate(w)]
            nrm = [[X.real(X.mul(t, X.cj(t))) for t in a] for a in rays]
            if w[0] == 0:
                base = [X.ZERO, X.ZERO, X.ONE]
                bw = X.real(G[2][2])
                sel = [x for x in range(1, 7) if nrm[x][0] == nrm[x][1] == 4]
                us = [[X.ONE, X.neg(X.cj(qdiv(rays[x][0], rays[x][1]))), X.ZERO] for x in sel]
            else:
                base = [X.ONE, X.ZERO, X.ZERO]
                bw = X.real(G[0][0])
                sel = [x for x in range(1, 7) if nrm[x][1] == nrm[x][2] == 4 and nrm[x][0] == 13]
                us = [[X.ZERO, X.ONE, X.neg(X.cj(qdiv(rays[x][1], rays[x][2])))] for x in sel]
            assert X.isz(X.dot(base, rays[0])) and all(X.isz(X.dot(u, rays[x])) for u, x in zip(us, sel))
            R = [[X.sub(G[i][j], X.mul((bw, Fr(0)), outer(base)[i][j])) for j in range(3)] for i in range(3)]
            L = [[c for c in WE.herm9(outer(u))] for u in us]          # 3 columns of 9
            Lm = [[L[k][r] for k in range(len(us))] for r in range(9)]
            t = WE.solve_exact(Lm, WE.herm9(R))
            ok = t is not None and bw >= 0 and all(x >= 0 for x in t) and len(sel) == 3
            if ok:     # re-verify the identity from scratch
                S = [[X.mul((bw, Fr(0)), outer(base)[i][j]) for j in range(3)] for i in range(3)]
                for tx, u in zip(t, us):
                    O = outer(u)
                    S = [[X.add(S[i][j], X.mul((tx, Fr(0)), O[i][j])) for j in range(3)] for i in range(3)]
                ok = S == G
            res[ws] = {'ok': ok, 't': None if t is None else [str(x) for x in t], 'base_weight': str(bw)}
        allw = wx['n_exact_ok'] + sum(1 for v in res.values() if v['ok'])
        out[lab] = {'rounding_ok': wx['n_exact_ok'], 'face_ok': sum(1 for v in res.values() if v['ok']),
                    'words_total': wx['n_words'], 'in_W_exact': allw == wx['n_words'], 'face_details': res}
        print('%-18s rounding %d + face %d / %d -> G in W exactly: %s' % (
            lab, wx['n_exact_ok'], out[lab]['face_ok'], wx['n_words'], out[lab]['in_W_exact']), flush=True)
    json.dump(out, open(os.path.join(HERE, 'face_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
