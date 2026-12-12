#!/usr/bin/env python3
"""Exact single-word cuts.  For each orbit representative (word w, numerical H)
of a polytope cut file: round H to an integer matrix over Z[w] (scale D), add
the least integer multiple s*I making H PSD on all seven planes a^perp, a in w
(exact 2x2 test: diagonal entries and determinant), then generate the orbit
under the 72 exact monomial symmetries.  Every exact cut H satisfies
Tr(H G) >= 0 for all G in W (G must lie in sum_{a in w} PSD(a^perp)).

Also includes the six structured cuts through I/3:
  H = [[-1, zeta, 0], [conj zeta, 0, 0], [0, 0, 1]] for word (0,1,1,1,1,1,1) and images.
Usage: exact_cuts.py CUTS.json OUT.json [D]
"""
import json
import sys

import numpy as np

from geom import Geometry, zmul, zconj, zadd, ZERO, SIXTH
from cert_ball_gen import k_from_float, qform


def plane_psd(geo, w, K):
    word = geo.words[w]
    for x, o in enumerate(word):
        u1, u2 = geo.plane_basis[3 * x + o]
        a = qform(K, u1, u1)
        b = qform(K, u2, u2)
        c = qform(K, u1, u2)
        assert a[1] == 0 and b[1] == 0
        if not (a[0] >= 0 and b[0] >= 0 and a[0] * b[0] - (c[0] * c[0] - c[0] * c[1] + c[1] * c[1]) >= 0):
            return False
    return True


def add_scalar(K, s):
    return [[(K[i][j][0] + (s if i == j else 0), K[i][j][1]) for j in range(3)] for i in range(3)]


def sym_matrix(sym):
    """exact monomial matrix U = P diag(1, zeta^a, zeta^b): U[P[i]][i] = d_i"""
    a, b = sym['d']
    d = [(1, 0), SIXTH[a], SIXTH[b]]
    U = [[ZERO] * 3 for _ in range(3)]
    for i in range(3):
        U[sym['P'][i]][i] = d[i]
    return U


def act_exact(sym, K):
    U = sym_matrix(sym)
    Kc = [[zconj(K[i][j]) for j in range(3)] for i in range(3)] if sym['conj'] else K
    # U Kc U^+
    out = [[ZERO] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = ZERO
            for k in range(3):
                for l in range(3):
                    if U[i][k] != ZERO and U[j][l] != ZERO:
                        s = zadd(s, zmul(zmul(U[i][k], Kc[k][l]), zconj(U[j][l])))
            out[i][j] = s
    return out


def main():
    src, out = sys.argv[1], sys.argv[2]
    D = float(sys.argv[3]) if len(sys.argv) > 3 else 1e6
    geo = Geometry()
    syms = geo.symmetries()
    from oracle import hmat, hvec
    d = json.load(open(src))
    cuts = [(c['word'], hmat(c['H'])) for c in d['cuts']]
    # orbit representatives: first cut of each orbit (by word orbit and matrix)
    exact = {}
    nrep = 0
    for w, H in cuts:
        key0 = None
        H = H / np.abs(H).max()
        K = k_from_float(H, D)
        s = 0
        if not plane_psd(geo, w, K):
            s = 1
            while not plane_psd(geo, w, add_scalar(K, s)):
                s *= 2
            lo, hi = s // 2, s
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if plane_psd(geo, w, add_scalar(K, mid)):
                    hi = mid
                else:
                    lo = mid
            s = hi
        K = add_scalar(K, s)
        assert plane_psd(geo, w, K)
        k = (w, json.dumps(K))
        if any(k == kk for kk in exact):
            continue
        # skip if this cut is already an image of an earlier exact cut (approximately)
        if (w, tuple(np.round(hvec(H), 4))) in exact.get('_seen', set()):
            continue
        nrep += 1
        for sym in syms:
            w2 = sym['word_perm'][w]
            K2 = act_exact(sym, K)
            assert plane_psd(geo, w2, K2)
            exact[(w2, json.dumps(K2))] = (w2, K2)
        seen = exact.setdefault('_seen', set())
        for sym in syms:
            from geom import act_G
            H2 = act_G(sym, H)
            seen.add((sym['word_perm'][w], tuple(np.round(hvec(H2), 4))))
    exact.pop('_seen', None)
    # structured cuts through I/3
    zeta = SIXTH[1]
    w0 = geo.widx[(0, 1, 1, 1, 1, 1, 1)]
    Hs = [[(-1, 0), zeta, ZERO], [zconj(zeta), (0, 0), ZERO], [ZERO, ZERO, (1, 0)]]
    assert plane_psd(geo, w0, Hs), 'structured cut not PSD on its planes'
    for sym in syms:
        w2 = sym['word_perm'][w0]
        K2 = act_exact(sym, Hs)
        assert plane_psd(geo, w2, K2)
        exact[(w2, json.dumps(K2))] = (w2, K2)
    lst = [{'word': list(geo.words[w]), 'H': [[list(K[i][j]) for j in range(3)] for i in range(3)]}
           for (w, K) in exact.values()]
    json.dump({'cuts': lst, 'note': 'exact single-word cuts, Z[w] integer entries (a,b) = a + b w'}, open(out, 'w'))
    print('orbit representatives', nrep, 'exact cuts', len(lst))


if __name__ == '__main__':
    main()
