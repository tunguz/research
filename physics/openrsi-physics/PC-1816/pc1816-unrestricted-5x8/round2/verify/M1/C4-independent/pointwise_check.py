#!/usr/bin/env python3
"""Second, structurally different exact check: evaluate every certificate pointwise at random
rational Hermitian positive-definite X (Gaussian-rational arithmetic with Fractions, no sympy).
At each point: vertex expressions times their removed factors equal the construction, residual
identities hold, and the Positivstellensatz identity LHS == RHS holds with RHS > 0.
(A polynomial identity that fails would be caught with high probability; this cross-checks the
symbolic run of indep_check.py, it is not by itself a proof.)"""
import json
import os
import random
import sys
from fractions import Fraction as Fr

E = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
OUT = os.path.dirname(os.path.abspath(__file__))


class G:  # Gaussian rational
    __slots__ = ('r', 'i')

    def __init__(self, r, i=0):
        self.r = Fr(r)
        self.i = Fr(i)

    def __add__(s, o):
        return G(s.r + o.r, s.i + o.i)

    def __sub__(s, o):
        return G(s.r - o.r, s.i - o.i)

    def __mul__(s, o):
        return G(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

    def c(s):
        return G(s.r, -s.i)

    def eq(s, o):
        return s.r == o.r and s.i == o.i


Z = G(0)
O1 = G(1)


def mm(A, B):
    return [[A[r][0] * B[0][c] + A[r][1] * B[1][c] + A[r][2] * B[2][c] for c in range(3)] for r in range(3)]


def mv(A, v):
    return [A[r][0] * v[0] + A[r][1] * v[1] + A[r][2] * v[2] for r in range(3)]


def adj(A):
    out = [[None] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rows = [i for i in range(3) if i != c]
            cols = [j for j in range(3) if j != r]
            m = A[rows[0]][cols[0]] * A[rows[1]][cols[1]] - A[rows[0]][cols[1]] * A[rows[1]][cols[0]]
            out[r][c] = m if (r + c) % 2 == 0 else Z - m
    return out


def evalpoly(lst, x, cplx=True):
    s = G(0)
    for item in lst:
        mon = item[0]
        re = Fr(item[1])
        im = Fr(item[2]) if (cplx and len(item) == 3) else Fr(0)
        t = Fr(1)
        for v, e in zip(x, mon):
            if e:
                t *= v ** e
        s = s + G(re * t, im * t)
    return s


def point(rng, pf):
    off = [Fr(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(6)]
    if pf:
        off[1] = Fr(0)  # b01
        off[5] = Fr(0)  # b12
    a01, b01, a02, b02, a12, b12 = off
    rows = [abs(a01) + abs(b01) + abs(a02) + abs(b02), abs(a01) + abs(b01) + abs(a12) + abs(b12),
            abs(a02) + abs(b02) + abs(a12) + abs(b12)]
    d = [rows[k] + Fr(rng.randint(1, 6), rng.randint(1, 4)) for k in range(3)]   # diagonally dominant => PD
    x = [d[0], d[1], d[2], a01, b01, a02, b02, a12, b12]
    X = [[G(d[0]), G(a01, b01), G(a02, b02)],
         [G(a01, -b01), G(d[1]), G(a12, b12)],
         [G(a02, -b02), G(a12, -b12), G(d[2])]]
    return x, X


def atoms(X):
    A = adj(X)
    X2 = mm(X, X)
    A2 = mm(A, A)

    def pmin(M, i, j):
        return (M[i][i] * M[j][j] - M[i][j] * M[j][i]).r

    det = (X[0][0] * A[0][0] + X[0][1] * A[1][0] + X[0][2] * A[2][0]).r
    at = {'det': det}
    for i in range(3):
        at[f'd{i}'] = X[i][i].r
        at[f'q{i}'] = X2[i][i].r
        at[f'p{i}'] = A2[i][i].r
    for i, j in ((0, 1), (0, 2), (1, 2)):
        at[f'm{i}{j}'] = pmin(X, i, j)
        at[f'n{i}{j}'] = pmin(X2, i, j)
    return at, A


def check_at(cert, x, X):
    at, A = atoms(X)
    for k, v in at.items():
        assert v > 0, f'atom {k} not positive at a PD point'
    sq = {f'sq{k}': x[k] ** 2 for k in range(3, 9)}
    mode = cert.get('mode', 'B')
    pw = {}

    def M(n):
        e = n if mode == 'B' else -n
        if e == 0:
            return None
        if e not in pw:
            base = X if e > 0 else A
            R = base
            for _ in range(abs(e) - 1):
                R = mm(R, base)
            pw[e] = R
        return pw[e]

    def ap(n, v):
        R = M(n)
        return list(v) if R is None else mv(R, v)

    def gfac(names):
        g = Fr(1)
        for nm in names:
            g *= at[nm]
        return g

    facts = {f['id']: f for f in cert['facts']}
    V = {}
    for s in cert['expressions']:
        v = tuple(s['v'])
        if s['rule'] == 'REF':
            V[v] = [O1 if t == v[1] else Z for t in range(3)]
            continue
        given = [evalpoly(c, x) for c in s['expr']]
        g = gfac(s['removed'])
        if s['rule'] == 'PROPX':
            raw = ap(s['k'], V[tuple(s['w'])])
        else:
            y1 = ap(s['m'][0] - 1, V[tuple(s['w'][0])])
            y2 = ap(s['m'][1] - 1, V[tuple(s['w'][1])])
            cr = [y1[1] * y2[2] - y1[2] * y2[1], y1[2] * y2[0] - y1[0] * y2[2], y1[0] * y2[1] - y1[1] * y2[0]]
            raw = [t.c() for t in cr]
        for t in range(3):
            assert raw[t].eq(given[t] * G(g)), f'expression {v} fails pointwise'
        V[v] = given
    res = []
    for r in cert['residuals']:
        a, b, m = tuple(r['a']), tuple(r['b']), r['m']
        y = ap(m - 1, V[b])
        raw = V[a][0].c() * y[0] + V[a][1].c() * y[1] + V[a][2].c() * y[2]
        val = evalpoly(r['poly'], x)
        assert raw.eq(val * G(gfac(r['removed']))), 'residual fails pointwise'
        res.append(val)
    ps = cert['positivstellensatz']
    lhs = Fr(0)
    for mlt in ps['multipliers']:
        lam = evalpoly([[mu, c] for mu, c in mlt['poly']], x, cplx=False).r
        comp = res[mlt['residual']].r if mlt['part'] == 're' else res[mlt['residual']].i
        lhs += lam * comp
    rhs = Fr(0)
    for t in ps['terms']:
        v = Fr(t['coef'])
        for nm in t['atoms']:
            v *= at[nm] if nm in at else sq[nm]
        rhs += v
    assert rhs > 0, 'rhs not positive'
    assert lhs == rhs, 'identity fails pointwise'
    return float(rhs)


def main():
    rng = random.Random(4242)
    out = []
    for sub in ('certificates', os.path.join('certificates', 'prov_certs')):
        d = os.path.join(E, sub)
        for fn in sorted(os.listdir(d)):
            if not fn.endswith('.json'):
                continue
            cert = json.load(open(os.path.join(d, fn)))
            pf = bool(cert.get('phase_fix'))
            ok = True
            err = None
            npts = 4
            try:
                for _ in range(npts):
                    x, X = point(rng, pf)
                    check_at(cert, x, X)
            except AssertionError as ex:
                ok = False
                err = str(ex)
            out.append({'file': fn, 'ok': ok, 'points': npts, 'phase_fix_points': pf, 'error': err})
            print(fn, 'OK' if ok else f'FAIL {err}', flush=True)
    summ = {'checked': len(out), 'ok': sum(o['ok'] for o in out)}
    print(json.dumps(summ))
    json.dump({'summary': summ, 'results': out}, open(os.path.join(OUT, 'pointwise_check.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
