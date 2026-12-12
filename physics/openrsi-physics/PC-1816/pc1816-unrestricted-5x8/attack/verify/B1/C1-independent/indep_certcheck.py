#!/usr/bin/env python3
"""Independent checker for the track's exact certificates (written from scratch; reads the JSON only).

Semantics re-derived here (K = G^-1 positive definite, Schmidt rank 3; s_v steered vectors, nonzero):
  REL(a,b,m):  s_a^* K^m s_b = 0          (symmetric in a,b)
  PROP(a,b,k): s_a = mu K^k s_b, mu != 0
  setting: a != b in the same setting, m = 1 (K-orthonormality);  edge: {a,b} an edge, m = 0
  transfer: PROP(a,b,k) + REL(c,d,m) with b in {c,d}  ->  REL(a, other, m - k)
                                         with a in {c,d}  ->  REL(b, other, m + k)
  perp: REL(a,c,m1) REL(a,d,m2) REL(b,c,m3) REL(b,d,m4), m1-m2 == m3-m4, and an independence witness
        REL(c,d,r) (any r; then c and K^j d are independent for all j)  ->  PROP(a,b, m3-m1)
  contradictions: positivity  PROP(a,b,k) + REL(a,b,m) (b^*K^(m+k) b > 0);  self_orthogonal REL(a,a,m).
Algebraic part (coordinates = K-orthonormal basis of the reference setting, N = matrix of K there,
s_a^* K^m s_b = a^* N^(m-1) b; mode B: X = N, mode A: X = N^-1; M(j) = a positive multiple of N^j):
  REF: V(ref,i) = e_i;  PROPX: V(v) = M(k) V(w) / g;  CROSS: V(v) = conj(M(m1-1)V(w1) x M(m2-1)V(w2)) / g
  (g a product of strictly positive atoms, division exact), so V(v) = lambda v (lambda possibly 0).
  residual r: g r = V(a)^* M(m-1) V(b) for a verified REL(a,b,m) -> r = 0 at every realization.
  identity: sum mult_k * (Re|Im) r_k == sum c_j prod atoms_j (c_j >= 0), some c_j > 0 on strict atoms only.
  phase fix: x4 = x8 = 0 (Im X01 = Im X12 = 0) is WLOG by diagonal-unitary rephasing of the reference basis.
"""
import glob
import json
import os
import sys
from fractions import Fraction

from sympy import QQ
from sympy.polys.rings import ring

R, *xs = ring(','.join(f'x{i}' for i in range(9)), QQ)
ZERO = R(0)
ONE = R(1)


class C:
    """complex polynomial re + i im"""
    __slots__ = ('re', 'im')

    def __init__(self, re, im=None):
        self.re = re
        self.im = ZERO if im is None else im

    def __add__(self, o):
        return C(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return C(self.re, -self.im)

    def iszero(self):
        return self.re == 0 and self.im == 0

    def eq(self, o):
        return (self - o).iszero()



def make_env(pf):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = xs
    if pf:
        b01 = ZERO
        b12 = ZERO
    Xm = [[C(d0), C(a01, b01), C(a02, b02)],
          [C(a01, -b01), C(d1), C(a12, b12)],
          [C(a02, -b02), C(a12, -b12), C(d2)]]
    ADJ = adj(Xm)
    DETc = sum((Xm[0][k] * ADJ[k][0] for k in range(3)), C(ZERO))
    P_ = mmul(Xm, ADJ)
    for i in range(3):
        for j in range(3):
            assert P_[i][j].eq(DETc if i == j else C(ZERO))
    X2 = mmul(Xm, Xm)
    ADJ2 = mmul(ADJ, ADJ)
    STRICT = {'d0': d0, 'd1': d1, 'd2': d2,
              'm01': realpart(det2(Xm, [0, 1], [0, 1])), 'm02': realpart(det2(Xm, [0, 2], [0, 2])),
              'm12': realpart(det2(Xm, [1, 2], [1, 2])), 'det': realpart(DETc),
              'q0': realpart(X2[0][0]), 'q1': realpart(X2[1][1]), 'q2': realpart(X2[2][2]),
              'n01': realpart(det2(X2, [0, 1], [0, 1])), 'n02': realpart(det2(X2, [0, 2], [0, 2])),
              'n12': realpart(det2(X2, [1, 2], [1, 2])),
              'p0': realpart(ADJ2[0][0]), 'p1': realpart(ADJ2[1][1]), 'p2': realpart(ADJ2[2][2])}
    SQ = {f'sq{k}': (xs[k] * xs[k] if not (pf and k in (4, 8)) else ZERO) for k in range(3, 9)}
    return {'X': Xm, 'ADJ': ADJ, 'STRICT': STRICT, 'SQ': SQ, 'pf': pf}


def realpart(c):
    assert c.im == 0
    return c.re


def mmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(3)), C(ZERO)) for j in range(3)] for i in range(3)]


def mvec(A, v):
    return [sum((A[i][k] * v[k] for k in range(3)), C(ZERO)) for i in range(3)]


def det2(A, r, c):
    return A[r[0]][c[0]] * A[r[1]][c[1]] - A[r[0]][c[1]] * A[r[1]][c[0]]


def adj(A):
    out = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rr = [k for k in range(3) if k != j]
            cc = [k for k in range(3) if k != i]
            m = det2(A, rr, cc)
            out[i][j] = m if (i + j) % 2 == 0 else C(-m.re, -m.im)
    return out


ENV = None


def atom(name):
    if name in ENV['STRICT']:
        return ENV['STRICT'][name], True
    if name in ENV['SQ']:
        return ENV['SQ'][name], False
    raise ValueError('unknown atom ' + name)


def Mpow(j, mode):
    """matrix proportional (positive factor) to N^j, N = matrix of K;  None = identity"""
    e = j if mode == 'B' else -j        # power of X
    if e == 0:
        return None
    base = ENV['X'] if e > 0 else ENV['ADJ']
    M = base
    for _ in range(abs(e) - 1):
        M = mmul(M, base)
    return M


def app(j, v, mode):
    M = Mpow(j, mode)
    return v if M is None else mvec(M, v)


def fix(p):
    if ENV['pf'] and p != 0:
        return p.subs([(xs[4], 0), (xs[8], 0)])
    return p


def parse_cpoly(lst):
    re = ZERO
    im = ZERO
    for ex, cr, ci in lst:
        mono = ONE
        for k, e in enumerate(ex):
            if e:
                mono = mono * xs[k] ** e
        re = re + QQ(Fraction(cr).numerator, Fraction(cr).denominator) * mono
        im = im + QQ(Fraction(ci).numerator, Fraction(ci).denominator) * mono
    return C(fix(re), fix(im))


def parse_rpoly(lst):
    p = ZERO
    for ex, cr in lst:
        mono = ONE
        for k, e in enumerate(ex):
            if e:
                mono = mono * xs[k] ** e
        p = p + QQ(Fraction(cr).numerator, Fraction(cr).denominator) * mono
    return fix(p)


def cross(p, q):
    return [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]


def hdot(p, q):
    return sum((p[k].conj() * q[k] for k in range(3)), C(ZERO))


def divide_exact(c, g):
    """c (complex poly) / g (real poly); must be exact"""
    if g == ONE:
        return c
    qr, rr = divmod(c.re, g)
    qi, ri = divmod(c.im, g)
    if rr != 0 or ri != 0:
        raise AssertionError('inexact division')
    return C(qr, qi)


def subst_phase(p):
    return p.subs([(xs[4], 0), (xs[8], 0)]) if hasattr(p, 'subs') else p


def T(v):
    return (int(v[0]), int(v[1]))


def check(cert, core_edges):
    log = []
    E = {frozenset((T(e[0]), T(e[1]))) for e in cert['edges']}
    if core_edges is not None:
        Ec = {frozenset((T(e[0]), T(e[1]))) for e in core_edges}
        assert E == Ec, 'certificate edges differ from the saved core'
    facts = {}
    used_edges = set()
    for f in cert['facts']:
        fid = f['id']
        assert fid not in facts
        if f['type'] == 'REL':
            a, b, m = T(f['a']), T(f['b']), int(f['m'])
            r = f['rule']
            if r == 'setting':
                assert a[0] == b[0] and a != b and m == 1
            elif r == 'edge':
                assert frozenset((a, b)) in E and m == 0 and a[0] != b[0]
                used_edges.add(frozenset((a, b)))
            elif r == 'transfer':
                p, q = [facts[i] for i in f['premises']]
                assert p[0] == 'PROP' and q[0] == 'REL'
                _, pa, pb, k = p
                _, c, d, mq = q
                ok = False
                for (x, y) in ((c, d), (d, c)):
                    # x is the vertex being replaced
                    if x == pb and {a, b} == {pa, y} and m == mq - k and (a, b) in ((pa, y), (y, pa)):
                        ok = True
                    if x == pa and {a, b} == {pb, y} and m == mq + k:
                        ok = True
                assert ok, ('bad transfer', f)
            else:
                raise AssertionError('unknown REL rule ' + r)
            facts[fid] = ('REL', a, b, m)
        elif f['type'] == 'PROP':
            assert f['rule'] == 'perp', f['rule']
            a, b, k = T(f['a']), T(f['b']), int(f['k'])
            c, d = T(f['pair'][0]), T(f['pair'][1])
            prem = [facts[i] for i in f['premises']]
            assert all(p[0] == 'REL' for p in prem)

            def mfind(x, y):
                ms = [p[3] for p in prem if {p[1], p[2]} == {x, y} and (x != y or p[1] == p[2])]
                return ms

            ok = False
            for m1 in mfind(a, c):
                for m2 in mfind(a, d):
                    for m3 in mfind(b, c):
                        for m4 in mfind(b, d):
                            if m1 - m2 == m3 - m4 and k == m3 - m1:
                                ok = True
            assert ok, ('bad perp premises', f)
            ind = f['indep']
            assert ind['kind'] == 'rel', ind
            w = facts[ind['fact']]
            assert w[0] == 'REL' and {w[1], w[2]} == {c, d}, ('bad independence witness', f)
            facts[fid] = ('PROP', a, b, k)
        else:
            raise AssertionError('unknown fact type')
    if cert['method'] == 'combinatorial':
        con = cert['contradiction']
        if con['rule'] == 'positivity':
            p = facts[con['prop']]
            r = facts[con['rel']]
            assert p[0] == 'PROP' and r[0] == 'REL' and {p[1], p[2]} == {r[1], r[2]}
        elif con['rule'] == 'self_orthogonal':
            r = facts[con['rel']] if 'rel' in con else facts[con['fact']]
            assert r[0] == 'REL' and r[1] == r[2]
        else:
            raise AssertionError('unknown contradiction ' + con['rule'])
        return {'ok': True, 'method': 'combinatorial', 'used_edges': len(used_edges)}
    # algebraic
    global ENV
    pf = bool(cert.get('phase_fix'))
    ENV = make_env(pf)
    mode = cert.get('mode', 'B')
    assert mode in ('A', 'B')
    ref = int(cert['reference'])
    V = {}
    for s in cert['expressions']:
        v = T(s['v'])
        g = ONE
        for nm in s.get('removed', []):
            p, strict = atom(nm)
            assert strict
            g = g * p
        if s['rule'] == 'REF':
            assert v[0] == ref
            raw = [C(ONE) if i == v[1] else C(ZERO) for i in range(3)]
            assert g == ONE
        elif s['rule'] == 'PROPX':
            p = facts[s['prop']]
            assert p[0] == 'PROP'
            w, k = T(s['w']), int(s['k'])
            assert (p[1], p[2], p[3]) in ((v, w, k), (w, v, -k)) or (p[1], p[2]) == (v, w) and p[3] == k, \
                ('PROPX orientation', s, p)
            if not ((p[1], p[2], p[3]) == (v, w, k) or (p[1], p[2], p[3]) == (w, v, -k)):
                raise AssertionError('PROPX mismatch')
            raw = app(k, V[w], mode)
        elif s['rule'] == 'CROSS':
            r1, r2 = [facts[i] for i in s['rels']]
            w1, w2 = T(s['w'][0]), T(s['w'][1])
            m1, m2 = [int(t) for t in s['m']]
            assert r1[0] == 'REL' and {r1[1], r1[2]} == {v, w1} and r1[3] == m1
            assert r2[0] == 'REL' and {r2[1], r2[2]} == {v, w2} and r2[3] == m2
            p1 = app(m1 - 1, V[w1], mode)
            p2 = app(m2 - 1, V[w2], mode)
            raw = [t.conj() for t in cross(p1, p2)]
        else:
            raise AssertionError('unknown expression rule')
        val = [divide_exact(t, g) for t in raw]
        given = [parse_cpoly(comp) for comp in s['expr']]
        assert all(val[i].eq(given[i]) for i in range(3)), ('expression mismatch', s['rule'], v)
        V[v] = val
    res = []
    for r in cert['residuals']:
        a, b, m = T(r['a']), T(r['b']), int(r['m'])
        fct = facts[r['rel']]
        assert fct[0] == 'REL' and {fct[1], fct[2]} == {a, b} and fct[3] == m
        g = ONE
        for nm in r.get('removed', []):
            p, strict = atom(nm)
            assert strict
            g = g * p
        raw = hdot(V[a], app(m - 1, V[b], mode))
        val = divide_exact(raw, g)
        given = parse_cpoly(r['poly'])
        assert val.eq(given), ('residual mismatch', r['rel'])
        res.append(val)
    ps = cert['positivstellensatz']
    lhs = ZERO
    for mu in ps['multipliers']:
        rk = res[mu['residual']]
        part = rk.re if mu['part'] == 're' else rk.im
        assert mu['part'] in ('re', 'im')
        lhs = lhs + parse_rpoly(mu['poly']) * part
    rhs = ZERO
    strict_pos = False
    for t in ps['terms']:
        c = Fraction(t['coef'])
        assert c >= 0
        prod = ONE
        allstrict = True
        for nm in t['atoms']:
            p, s_ = atom(nm)
            prod = prod * p
            allstrict = allstrict and s_
        rhs = rhs + QQ(c.numerator, c.denominator) * prod
        if c > 0 and allstrict:
            strict_pos = True
    diff = fix(lhs - rhs)
    assert diff == 0, 'Positivstellensatz identity fails'
    assert strict_pos, 'no strictly positive term'
    return {'ok': True, 'method': 'algebraic', 'mode': mode, 'ref': ref, 'phase_fix': pf,
            'deg': ps.get('degree'), 'used_edges': len(used_edges), 'n_terms': len(ps['terms'])}


def main():
    certdir, nm_state, x4_state = sys.argv[1:4]
    which = sys.argv[4] if len(sys.argv) > 4 else 'P4,X4'
    cores = {'P4': json.load(open(nm_state))['cores'], 'X4': json.load(open(x4_state))['cores']}
    out = {}
    for tag in which.split(','):
        for fn in sorted(glob.glob(os.path.join(certdir, f'{tag}_core*.json'))):
            cert = json.load(open(fn))
            idx = int(os.path.basename(fn)[len(tag) + 5:len(tag) + 8])
            assert cert['source']['tag'] == tag and int(cert['source']['core_index']) == idx
            name = os.path.basename(fn)
            try:
                r = check(cert, cores[tag][idx])
                r['distinct_rays_assumed'] = cert['assumptions'].get('distinct_rays')
            except Exception as e:  # report, do not hide
                r = {'ok': False, 'error': repr(e)[:300]}
            out[name] = r
            print(name, json.dumps(r), flush=True)
    print('PASSED', sum(r['ok'] for r in out.values()), 'of', len(out))
    json.dump(out, open('logs/certcheck_results.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
