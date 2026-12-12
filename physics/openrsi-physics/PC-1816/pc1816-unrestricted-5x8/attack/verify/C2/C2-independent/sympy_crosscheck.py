#!/usr/bin/env python3
"""Second exact arithmetic system (sympy, independent of exactlib.Q) on a
random sample of certificates (track's and mine).  Rays are rebuilt in sympy
from the library value lists directly (exp(2 pi i k/6) written as
cos + I sin with sqrt(3)), H entries converted to sympy numbers, and PSD-ness
of M = P H P (P = |r|^2 I - r r^dag) is tested through the characteristic
polynomial: a Hermitian matrix is PSD iff its coefficients e1 = tr M,
e2 = sum of 2x2 principal minors, e3 = det M are all >= 0."""
import itertools
import json
import os
import random
import sys

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
RES = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')

S3 = sp.sqrt(3)
VALS = {
    'e57': [0] + [sp.Rational(1) if k == 0 else sp.nsimplify(sp.cos(sp.pi * k / 3)) + sp.I * sp.nsimplify(sp.sin(sp.pi * k / 3))
                  for k in range(6)],
    'gauss2': [0, 1, -1, sp.I, -sp.I, 1 + sp.I, 1 - sp.I, -1 + sp.I, -1 - sp.I],
    'real2': [0, 1, -1, 2, -2],
}


def build(name):
    rays, reps = [], set()
    for v in itertools.product(VALS[name], repeat=3):
        v = sp.Matrix([sp.expand(x) for x in v])
        if all(x == 0 for x in v):
            continue
        k = next(i for i in range(3) if v[i] != 0)
        nk = sp.expand(v[k] * sp.conjugate(v[k]))          # rational |v_k|^2
        c = [sp.expand(x * sp.conjugate(v[k]) / nk) for x in v]
        key = tuple(sp.srepr(z) for z in c)
        if key in reps:
            continue
        reps.add(key)
        rays.append(v)
    n = len(rays)
    orth = [[sp.expand((rays[i].H * rays[j])[0]) == 0 for j in range(n)] for i in range(n)]
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) if orth[i][j]
             for k in range(j + 1, n) if orth[i][k] and orth[j][k]]
    return rays, bases


def psd_charpoly(M):
    e1 = sp.simplify(M.trace())
    e2 = sp.simplify(sum(M[i, i] * M[j, j] - M[i, j] * M[j, i] for i, j in ((0, 1), (0, 2), (1, 2))))
    e3 = sp.simplify(M.det())
    vals = [sp.nsimplify(sp.expand(e)) for e in (e1, e2, e3)]
    for e in vals:
        assert sp.im(e) == 0, e
    return all(sp.re(e) >= 0 for e in vals), vals


def check(name, rays, bases, idx, word, Hs, fmt):
    H = sp.zeros(3, 3)
    for i in range(3):
        for j in range(3):
            p, q = sp.Rational(Hs[i][j][0]), sp.Rational(Hs[i][j][1])
            if fmt == 'track-e57':          # p + q*omega
                H[i, j] = p + q * (sp.Rational(-1, 2) + sp.I * S3 / 2)
            elif fmt == 'own-e57':          # a + b*sqrt(-3)
                H[i, j] = p + q * sp.I * S3
            else:                           # p + q*i
                H[i, j] = p + q * sp.I
    assert sp.simplify(H - H.H) == sp.zeros(3, 3)
    tr = sp.nsimplify(sp.expand(H.trace()))
    if not (sp.im(tr) == 0 and tr < 0):
        return False, 'trace'
    for b, k in zip(idx, word):
        r = rays[bases[b][k]]
        P = (r.H * r)[0] * sp.eye(3) - r * r.H
        M = (P * H * P).applyfunc(sp.expand)
        ok, _ = psd_charpoly(M)
        if not ok:
            return False, 'not psd'
    return True, str(tr)


def main():
    rng = random.Random(2026)
    libs = {n: build(n) for n in VALS}
    print({n: (len(r), len(b)) for n, (r, b) in libs.items()}, flush=True)
    items = []
    recs6 = json.load(open(os.path.join(RES, 'exact_dead_words.json')))
    for r in rng.sample(recs6, 6):
        items.append(('track', 'e57', r['idx'], r['certified_word']['word'], r['certified_word']['certificate']['H'], 'track-e57'))
    recs5 = [json.loads(l) for l in open(os.path.join(RES, 'exact_dead5.jsonl'))]
    for r in rng.sample(recs5, 14):
        items.append(('track', r['lib'], r['idx'], r['certified_word']['word'], r['certified_word']['certificate']['H'],
                      'track-e57' if r['lib'] == 'e57' else 'qi'))
    own = [json.loads(l) for l in open(os.path.join(HERE, 'own_certs_nohint.jsonl'))]
    for r in rng.sample(own, 14):
        items.append(('own-nohint', r['lib'], r['idx'], r['word'], r['certificate']['H'], 'own-e57' if r['lib'] == 'e57' else 'qi'))
    out = []
    for src, lib, idx, word, Hs, fmt in items:
        rays, bases = libs[lib]
        ok, info = check(lib, rays, bases, idx, word, Hs, fmt)
        out.append({'source': src, 'lib': lib, 'idx': idx, 'word': word, 'ok': ok, 'info': info})
        print(src, lib, idx, word, ok, info, flush=True)
    json.dump({'n': len(out), 'ok': sum(o['ok'] for o in out), 'items': out},
              open(os.path.join(HERE, 'sympy_crosscheck.json'), 'w'), indent=1)
    print('ok %d / %d' % (sum(o['ok'] for o in out), len(out)))


if __name__ == '__main__':
    main()
