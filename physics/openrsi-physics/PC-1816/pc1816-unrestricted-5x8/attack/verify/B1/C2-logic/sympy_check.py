#!/usr/bin/env python3
"""Fully symbolic re-check (sympy, a polynomial engine independent of both checkers) of algebraic
P4 certificates: rebuild every vertex expression from its rule, compare with the stored expression
(exact polynomial identity), rebuild every residual, and expand the Positivstellensatz identity.
usage: <venv python> sympy_check.py CERT_DIR core1,core2,...
"""
import json
import os
import sys
import time

import sympy as sp

d0, d1, d2, a01, b01, a02, b02, a12, b12 = sp.symbols('d0 d1 d2 a01 b01 a02 b02 a12 b12', real=True)
VARS = [d0, d1, d2, a01, b01, a02, b02, a12, b12]
I = sp.I
X = sp.Matrix([[d0, a01 + I * b01, a02 + I * b02],
               [a01 - I * b01, d1, a12 + I * b12],
               [a02 - I * b02, a12 - I * b12, d2]])
ADJ = X.adjugate()
DET = sp.expand(X.det())
X2 = (X * X).applyfunc(sp.expand)
ADJ2 = (ADJ * ADJ).applyfunc(sp.expand)


def minor2(M, i, j):
    return sp.expand(M[i, i] * M[j, j] - M[i, j] * M[j, i])


ATOMS = {'d0': d0, 'd1': d1, 'd2': d2, 'det': DET,
         'm01': minor2(X, 0, 1), 'm02': minor2(X, 0, 2), 'm12': minor2(X, 1, 2),
         'q0': X2[0, 0], 'q1': X2[1, 1], 'q2': X2[2, 2],
         'n01': minor2(X2, 0, 1), 'n02': minor2(X2, 0, 2), 'n12': minor2(X2, 1, 2),
         'p0': ADJ2[0, 0], 'p1': ADJ2[1, 1], 'p2': ADJ2[2, 2]}
for k in range(3, 9):
    ATOMS['sq%d' % k] = VARS[k] ** 2
POWC = {}


def Mn(n, mode):
    if mode == 'A':
        n = -n
    if n not in POWC:
        POWC[n] = ((X ** n) if n >= 0 else (ADJ ** (-n))).applyfunc(sp.expand)
    return POWC[n]


def poly(lst):
    s = 0
    for it in lst:
        mono, re = it[0], sp.Rational(it[1])
        im = sp.Rational(it[2]) if len(it) > 2 else 0
        t = re + I * im
        for v, e in zip(VARS, mono):
            t = t * v ** e
        s += t
    return sp.expand(s)


def vt(u):
    return (int(u[0]), int(u[1]))


def check(cert):
    mode = cert.get('mode', 'B')
    facts = {f['id']: f for f in cert['facts']}
    V = {}
    for s in cert['expressions']:
        v = vt(s['v'])
        if s['rule'] == 'REF':
            V[v] = sp.Matrix([1 if k == v[1] else 0 for k in range(3)])
            continue
        given = sp.Matrix([poly(c) for c in s['expr']])
        g = sp.Integer(1)
        for nm in s['removed']:
            g = g * ATOMS[nm]
        if s['rule'] == 'PROPX':
            raw = Mn(s['k'], mode) * V[vt(s['w'])]
        else:
            vecs = [Mn(m - 1, mode) * V[vt(w)] for w, m in zip(s['w'], s['m'])]
            c = vecs[0].cross(vecs[1])
            raw = c.applyfunc(lambda e: sp.conjugate(e))
        diff = (raw - g * given).applyfunc(sp.expand)
        assert all(e == 0 for e in diff), f'expression {v} mismatch'
        V[v] = given
    res = []
    for r in cert['residuals']:
        a, b, m = vt(r['a']), vt(r['b']), r['m']
        raw = sp.expand((V[a].H * (Mn(m - 1, mode) * V[b]))[0, 0])
        g = sp.Integer(1)
        for nm in r['removed']:
            g = g * ATOMS[nm]
        p = poly(r['poly'])
        assert sp.expand(raw - g * p) == 0, 'residual mismatch'
        res.append(p)
    ps = cert['positivstellensatz']
    sub = {b01: 0, b12: 0} if cert.get('phase_fix') else {}
    lhs = 0
    for mlt in ps['multipliers']:
        lam = poly([[mu, c, '0'] for mu, c in mlt['poly']])
        p = res[mlt['residual']]
        part = sp.expand((p + sp.conjugate(p)) / 2) if mlt['part'] == 're' else sp.expand((p - sp.conjugate(p)) / (2 * I))
        lhs += lam * part
    rhs = 0
    for t in ps['terms']:
        tp = sp.Rational(t['coef'])
        assert tp >= 0
        for nm in t['atoms']:
            tp = tp * ATOMS[nm]
        rhs += tp
    d = sp.expand((lhs - rhs).subs(sub))
    assert d == 0, 'identity fails'
    return True


if __name__ == '__main__':
    cdir = sys.argv[1]
    for k in [int(x) for x in sys.argv[2].split(',')]:
        t0 = time.time()
        cert = json.load(open(os.path.join(cdir, 'P4_core%03d.json' % k)))
        try:
            check(cert)
            st = 'OK'
        except AssertionError as ex:
            st = f'FAIL {ex}'
        print(json.dumps({'core': k, 'status': st, 'sec': round(time.time() - t0, 1)}), flush=True)
