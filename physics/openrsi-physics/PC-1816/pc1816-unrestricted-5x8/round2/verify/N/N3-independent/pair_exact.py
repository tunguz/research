#!/usr/bin/env python3
"""EXACT check (verifier N3): words of a given list are pairwise NOT
co-excludable by one Bob POVM at G = I, for E57 [10,11,12,14,16,19].

For a pair {w, w'} the excluding cone is
  C = cone{v v^dag : v = perp(a, a'), a in w, a' in w', a, a' non-parallel}
      + sum{PSD(a^perp) : a a ray shared by w and w'}
(every v orthogonal to a ray of w and a ray of w' is such a perp, or lies in
a^perp for a shared ray a).  Certificate of I not in C: Hermitian Y with
entries in Q(sqrt(-3)) such that v^dag Y v >= 0 for every listed v,
B^dag Y B >= 0 (2x2, checked by exact principal minors) for an exact basis B
of a^perp of every shared ray, and tr Y < 0.  Then tr(Y G) >= 0 on C but
tr(Y I) < 0.  Found by an LP/SDP (CVXPY), rounded, verified with Fractions.
If the listed words are pairwise incompatible, every cover of all words at
G = I needs at least that many Bob settings (integer and fractional).
Usage: pair_exact.py mu.json out.json
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import geom  # noqa: E402
from geom import mul, add, conj, herm, perp, same_line, ZERO  # noqa: E402

S3 = 3 ** 0.5


def exact_perp_basis(a):
    """two exact vectors spanning a^perp (Hermitian): perps of a with two std basis vectors"""
    E = [tuple((Fr(1), Fr(0)) if i == j else ZERO for i in range(3)) for j in range(3)]
    cands = [perp(a, e) for e in E]
    cands = [c for c in cands if not geom.is_zero_vec(c)]
    for b1, b2 in itertools.combinations(cands, 2):
        if not same_line(b1, b2):
            return b1, b2
    raise RuntimeError


def quad(Y, u, v):
    """u^dag Y v exactly; Y is 3x3 list of Q(sqrt-3) pairs"""
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(u[i]), Y[i][j]), v[j]))
    return s


def tofloat(v):
    return np.array([geom.tocomplex(x) for x in v])


def certify_pair(C, w1, w2, den=10 ** 6):
    r1 = [C.alice[x][w1[x]] for x in range(C.m)]
    r2 = [C.alice[x][w2[x]] for x in range(C.m)]
    lines = []
    for a in r1:
        for b in r2:
            if same_line(a, b):
                continue
            v = perp(a, b)
            if not any(same_line(v, c) for c in lines):
                lines.append(v)
    shared = [r1[x] for x in range(C.m) if w1[x] == w2[x]]
    # also rays equal across different slots
    for x in range(C.m):
        for y in range(C.m):
            if x != y and same_line(r1[x], r2[y]) and not any(same_line(r1[x], s) for s in shared):
                shared.append(r1[x])
    bases = [exact_perp_basis(a) for a in shared]
    # numerical LP/SDP for a strictly separating Y
    Y = cp.Variable((3, 3), hermitian=True)
    d = cp.Variable()
    cons = [cp.real(cp.trace(Y)) == -1, cp.abs(Y) <= 10]
    for v in lines:
        vf = tofloat(v)
        vf = vf / np.linalg.norm(vf)
        cons.append(cp.real(vf.conj() @ Y @ vf) >= d)
    for (b1, b2) in bases:
        B = np.array([tofloat(b1), tofloat(b2)]).T
        Q, _ = np.linalg.qr(B)
        cons.append(Q.conj().T @ Y @ Q - d * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(d), cons)
    prob.solve(solver='CLARABEL')
    if prob.value is None or prob.value <= 1e-9:
        return {'certified': False, 'delta': None if prob.value is None else float(prob.value),
                'nlines': len(lines), 'nshared': len(shared)}
    Yv = Y.value
    # round to Q(sqrt-3): entry = p + q i sqrt3
    Ye = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Ye[i][i] = (Fr(round(Yv[i, i].real * den), den), Fr(0))
        for j in range(i + 1, 3):
            p = Fr(round(Yv[i, j].real * den), den)
            q = Fr(round(Yv[i, j].imag / S3 * den), den)
            Ye[i][j] = (p, q)
            Ye[j][i] = (p, -q)
    tr = Ye[0][0][0] + Ye[1][1][0] + Ye[2][2][0]
    ok = tr < 0
    for v in lines:
        qv = quad(Ye, v, v)
        assert qv[1] == 0
        ok = ok and qv[0] >= 0
    for (b1, b2) in bases:
        m11 = quad(Ye, b1, b1)
        m22 = quad(Ye, b2, b2)
        m12 = quad(Ye, b1, b2)
        assert m11[1] == 0 and m22[1] == 0
        det = m11[0] * m22[0] - (m12[0] ** 2 + 3 * m12[1] ** 2)
        ok = ok and m11[0] >= 0 and m22[0] >= 0 and det >= 0
    return {'certified': bool(ok), 'delta': float(prob.value), 'nlines': len(lines), 'nshared': len(shared),
            'trace': str(tr), 'Y': [[[str(e[0]), str(e[1])] for e in row] for row in Ye]}


if __name__ == '__main__':
    mup, outp = sys.argv[1], sys.argv[2]
    d = json.load(open(mup))
    mu = np.array(d['final_mu'])
    C = geom.Config([10, 11, 12, 14, 16, 19])
    one = [i for i in range(C.nw) if mu[i] > 0.999]
    res = {'words': [list(C.words[i]) for i in one], 'pairs': [], 'label': 'exact'}
    allok = True
    for i, j in itertools.combinations(one, 2):
        r = certify_pair(C, C.words[i], C.words[j])
        r['pair'] = [list(C.words[i]), list(C.words[j])]
        res['pairs'].append(r)
        allok = allok and r['certified']
        if not r['certified']:
            print('NOT certified', r['pair'], r.get('delta'), flush=True)
    res['all_pairs_certified'] = allok
    res['n_words'] = len(one)
    res['n_pairs'] = len(res['pairs'])
    res['min_delta'] = min(p['delta'] for p in res['pairs'] if p['delta'] is not None)
    json.dump(res, open(outp, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'pairs'}))
