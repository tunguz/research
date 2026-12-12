#!/usr/bin/env python3
"""Exact certificates that W is EMPTY for a REAL RATIONAL Alice configuration
(no perfect game at any shared state, any number of Bob settings, arbitrary
finite Bob POVMs).

Certificate: words w_1..w_r and rational symmetric 3x3 matrices H_1..H_r with
  (a) H_j positive semidefinite on the plane a^perp of every ray a of w_j,
  (b) -(H_1 + ... + H_r) positive definite.
If some Bob setting excluded w_j, its rank-one refinement b_k (sum b_k b_k^T
= G, the real part of the Alice-side marginal operator in the steering picture)
would have each b_k orthogonal to some ray of w_j, so tr(G H_j) >= 0.
Summing gives tr(G sum H_j) >= 0, contradicting (b) for G >= 0, G != 0.
Complex Bob vectors: Alice rays are real, so replacing every b b^dagger by its
entrywise real part preserves the orthogonality relations (Re(b b^dag) is a
real PSD matrix supported in the real span of Re b, Im b, both orthogonal to
the real ray a) -- the argument of followup/README.md.  Hence real symmetric H
suffice.  All checks below are exact (fractions.Fraction).

Usage: wcert.py CFG.json [names...]   (default: all configs in the file)
"""
import json
import os
import sys
import warnings
from fractions import Fraction
from itertools import product

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
warnings.filterwarnings('ignore')


def int_vec(v, maxden=10 ** 6):
    """Integer vector proportional to a real vector with rational ratios."""
    v = np.asarray(v, dtype=float)
    fr = [Fraction(x).limit_denominator(maxden) for x in v]
    from math import lcm, gcd
    L = 1
    for f in fr:
        L = lcm(L, f.denominator)
    iv = [int(f * L) for f in fr]
    g = 0
    for x in iv:
        g = gcd(g, abs(x))
    iv = [x // g for x in iv]
    assert np.allclose(np.array(iv) / np.linalg.norm(iv), v / np.linalg.norm(v)) or \
        np.allclose(-np.array(iv) / np.linalg.norm(iv), v / np.linalg.norm(v))
    return iv


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def perp_basis(a):
    """Two independent integer vectors orthogonal to integer vector a."""
    for k in range(3):
        e = [0, 0, 0]
        e[k] = 1
        u = cross(a, e)
        if any(u):
            v = cross(a, u)
            return u, v
    raise ValueError


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def compress(H, u, v):
    Hu = [sum(H[i][j] * u[j] for j in range(3)) for i in range(3)]
    Hv = [sum(H[i][j] * v[j] for j in range(3)) for i in range(3)]
    return dot(u, Hu), dot(u, Hv), dot(v, Hv)


def psd2(a, b, c):
    return a >= 0 and c >= 0 and a * c - b * b >= 0


def posdef3(M):
    m1 = M[0][0]
    m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m3 = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
          - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
          + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    return m1 > 0 and m2 > 0 and m3 > 0


def find_cert(int_bases, words, eps_target=1e-3, den=10 ** 4):
    """int_bases: list of settings, each a list of 3 integer vectors.
    words: list of tuples.  Returns (ok, cert) with exact verification."""
    import cvxpy as cp
    planes = {}
    for x, B in enumerate(int_bases):
        for o, a in enumerate(B):
            planes[(x, o)] = perp_basis(a)
    Hs = [cp.Variable((3, 3), symmetric=True) for _ in words]
    eps = cp.Variable()
    cons = []
    for H, w in zip(Hs, words):
        for x, o in enumerate(w):
            u, v = planes[(x, o)]
            U = np.array([u, v], dtype=float).T
            Un = U / np.linalg.norm(U, axis=0)
            cons.append(Un.T @ H @ Un - eps * np.eye(2) >> 0)
        cons.append(cp.abs(H) <= 50)
    cons.append(-sum(Hs) - np.eye(3) >> 0)
    prob = cp.Problem(cp.Maximize(eps), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate') or eps.value is None or eps.value <= 1e-7:
        return False, {'status': prob.status, 'eps': None if eps.value is None else float(eps.value)}
    # rationalise and verify exactly
    for d in (den, 10 ** 5, 10 ** 6, 10 ** 7):
        Hr = []
        for H in Hs:
            Hv = (H.value + H.value.T) / 2
            Hr.append([[Fraction(Hv[i, j]).limit_denominator(d) for j in range(3)] for i in range(3)])
            for i in range(3):
                for j in range(i):
                    Hr[-1][i][j] = Hr[-1][j][i]
        ok = True
        for H, w in zip(Hr, words):
            for x, o in enumerate(w):
                u, v = planes[(x, o)]
                if not psd2(*compress(H, u, v)):
                    ok = False
                    break
            if not ok:
                break
        S = [[-sum(H[i][j] for H in Hr) for j in range(3)] for i in range(3)]
        if ok and posdef3(S):
            return True, {'eps': float(eps.value), 'den': d, 'words': [list(w) for w in words],
                          'H': [[[str(z) for z in row] for row in H] for H in Hr]}
    return False, {'status': 'rounding failed', 'eps': float(eps.value)}


def verify_cert(int_bases, cert):
    """Independent exact re-check of a stored certificate."""
    planes = {}
    for x, B in enumerate(int_bases):
        for o, a in enumerate(B):
            planes[(x, o)] = perp_basis(a)
    Hr = [[[Fraction(z) for z in row] for row in H] for H in cert['H']]
    for H in Hr:
        for i in range(3):
            for j in range(3):
                assert H[i][j] == H[j][i]
    for H, w in zip(Hr, cert['words']):
        assert len(w) == len(int_bases)
        for x, o in enumerate(w):
            u, v = planes[(x, o)]
            assert dot(u, int_bases[x][o]) == 0 and dot(v, int_bases[x][o]) == 0
            assert any(cross(u, v))
            assert psd2(*compress(H, u, v))
    S = [[-sum(H[i][j] for H in Hr) for j in range(3)] for i in range(3)]
    assert posdef3(S)
    return True


def main():
    import fam_common as FC
    import run_eval
    import povm_check as PC
    cfgs = json.load(open(sys.argv[1]))
    names = set(sys.argv[2:])
    out = {}
    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data',
                           'wcert_' + os.path.basename(sys.argv[1]).replace('.json', '') + '.json')
    if os.path.exists(outpath):
        out = json.load(open(outpath))
    for c in cfgs:
        if names and c['name'] not in names:
            continue
        if c['name'] in out and out[c['name']].get('ok'):
            continue
        al = FC.distinct_bases(run_eval.to_alice(c['alice']))
        if any(abs(z.imag) > 1e-12 for B in al for v in B for z in v):
            out[c['name']] = {'ok': False, 'reason': 'complex'}
            continue
        ib = [[int_vec(np.real(v)) for v in B] for B in al]
        C = FC.Config(al)
        cone = PC.Cone(C, None)
        exc = run_eval.word_excludable(C, cone)
        bad = [C.words[w] for w in range(len(C.words)) if not (exc >> w) & 1]
        if not bad:
            out[c['name']] = {'ok': False, 'reason': 'all words excludable at I'}
            continue
        ok, cert = find_cert(ib, bad)
        if not ok:
            ok, cert = find_cert(ib, list(C.words))
        if ok:
            verify_cert(ib, cert)
            cert['int_bases'] = ib
        out[c['name']] = {'ok': ok, **cert}
        print(c['name'], 'm', len(al), 'words', len(bad), 'cert', ok, cert.get('eps'), cert.get('den'), flush=True)
        json.dump(out, open(outpath, 'w'))
    print('certified', sum(1 for v in out.values() if v.get('ok')), 'of', len(out))


if __name__ == '__main__':
    main()
