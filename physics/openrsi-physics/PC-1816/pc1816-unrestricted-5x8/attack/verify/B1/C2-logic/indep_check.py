#!/usr/bin/env python3
"""Independent re-verification of the P4 core certificates (claim C2), standard library only.

Written from the mathematical statement, NOT by reusing check_certificates.py:
  (1) every derived fact is re-checked with an independent rule implementation
      (premises may appear in any order; conclusions in either orientation);
  (2) for algebraic certificates every construction step (REF / PROPX / CROSS), every residual
      and the Positivstellensatz identity is evaluated EXACTLY (Python integers / Gaussian
      integers) at random integer points, using independent 3x3 matrix code (powers, adjugate,
      determinant, cross product, atoms).  No symbolic polynomial arithmetic is shared with the
      original checker, so a bug there would show up as a mismatch here (Schwartz-Zippel:
      a nonzero polynomial of degree <= 40 vanishes at a uniformly random point of
      [-R, R]^9 with probability <= 40/(2R+1); R = 10**6, NPTS points per check);
  (3) the certified edge set is compared with the saved core;
  (4) at random positive-definite integer points every atom used is checked to be > 0 (or >= 0
      for squares) and the right-hand side of the identity is checked to be > 0.

usage: python3 indep_check.py CERT_DIR STATE_JSON [TAG] [NPTS]
"""
import json
import os
import random
import sys

R = 10 ** 6


# ---------------- Gaussian-integer (complex) arithmetic on pairs of ints
def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def conj(x):
    return (x[0], -x[1])


Z = (0, 0)
ONE = (1, 0)


def mat_from_z(z):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = z
    return [[(d0, 0), (a01, b01), (a02, b02)],
            [(a01, -b01), (d1, 0), (a12, b12)],
            [(a02, -b02), (a12, -b12), (d2, 0)]]


def mm(A, B):
    return [[add(add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])), mul(A[i][2], B[2][j])) for j in range(3)]
            for i in range(3)]


def mv(A, v):
    return [add(add(mul(A[i][0], v[0]), mul(A[i][1], v[1])), mul(A[i][2], v[2])) for i in range(3)]


def det2(a, b, c, d):
    return sub(mul(a, d), mul(b, c))


def adjugate(A):
    # adj(A)[i][j] = (-1)^(i+j) * det(A with row j and column i removed)
    out = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != j]
            cols = [c for c in range(3) if c != i]
            m = det2(A[rows[0]][cols[0]], A[rows[0]][cols[1]], A[rows[1]][cols[0]], A[rows[1]][cols[1]])
            out[i][j] = m if (i + j) % 2 == 0 else (-m[0], -m[1])
    return out


def det3(A):
    adj = adjugate(A)
    s = Z
    for k in range(3):
        s = add(s, mul(A[0][k], adj[k][0]))
    return s


def ident():
    return [[ONE if i == j else Z for j in range(3)] for i in range(3)]


def mpow(A, n):
    out = ident()
    for _ in range(n):
        out = mm(out, A)
    return out


def cross(x, y):
    return [sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0]))]


def hdot(x, y):
    s = Z
    for k in range(3):
        s = add(s, mul(conj(x[k]), y[k]))
    return s


class Point:
    def __init__(self, z):
        self.z = z
        self.X = mat_from_z(z)
        self.adj = adjugate(self.X)
        self.det = det3(self.X)
        self.X2 = mm(self.X, self.X)
        self.adj2 = mm(self.adj, self.adj)
        self.cache = {}
        a = {}
        for i in range(3):
            a['d%d' % i] = self.X[i][i]
            a['q%d' % i] = self.X2[i][i]
            a['p%d' % i] = self.adj2[i][i]
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            a['m%d%d' % (i, j)] = det2(self.X[i][i], self.X[i][j], self.X[j][i], self.X[j][j])
            a['n%d%d' % (i, j)] = det2(self.X2[i][i], self.X2[i][j], self.X2[j][i], self.X2[j][j])
        a['det'] = self.det
        self.strict = a
        for v in a.values():
            assert v[1] == 0, 'atom not real?'

    def atom(self, name):
        if name in self.strict:
            return self.strict[name]
        if name.startswith('sq'):
            k = int(name[2:])
            assert 3 <= k <= 8
            return (self.z[k] * self.z[k], 0)
        raise ValueError(name)

    def Mn(self, n, mode):
        """coordinate matrix of K^n up to a positive factor (independent definition)."""
        if mode == 'A':
            n = -n
        key = n
        if key not in self.cache:
            self.cache[key] = mpow(self.X, n) if n >= 0 else mpow(self.adj, -n)
        return self.cache[key]

    def poly(self, lst):
        s = Z
        for item in lst:
            mono = item[0]
            assert len(mono) == 9, 'monomial length'
            re = int_frac(item[1])
            im = int_frac(item[2]) if len(item) > 2 else (0, 1)
            val = 1
            for zi, e in zip(self.z, mono):
                assert e >= 0
                val *= zi ** e
            s = add(s, ratmul(val, re, im))
        return s


# Coefficients are rationals; to stay in integers we scale every polynomial evaluation by a common
# denominator.  Simpler: evaluate with Fractions.
from fractions import Fraction  # noqa: E402


def int_frac(s):
    f = Fraction(s)
    return (f.numerator, f.denominator)


def ratmul(val, re, im):
    return (Fraction(val * re[0], re[1]), Fraction(val * im[0], im[1]))


def vt(u):
    return (int(u[0]), int(u[1]))


# ---------------- (1) facts, independent implementation
def check_facts(cert, edges):
    P = cert['P']
    distinct = bool(cert['assumptions'].get('distinct_rays'))
    facts = {}

    def rel_orients(f):
        return [(vt(f['a']), vt(f['b']), f['m']), (vt(f['b']), vt(f['a']), f['m'])]

    def prop_orients(f):
        return [(vt(f['a']), vt(f['b']), f['k']), (vt(f['b']), vt(f['a']), -f['k'])]

    used_distinct = False
    for f in cert['facts']:
        fid = f['id']
        if fid in facts:
            raise AssertionError('dup id')
        a, b = vt(f['a']), vt(f['b'])
        for w in (a, b):
            assert 0 <= w[0] < P and 0 <= w[1] < 3
        prem = []
        for p in f['premises']:
            assert p in facts, 'premise not established earlier'
            prem.append(facts[p])
        rule = f['rule']
        ok = False
        if f['type'] == 'REL':
            m = f['m']
            if rule == 'setting':
                ok = (a[0] == b[0] and a[1] != b[1] and m == 1 and not prem)
            elif rule == 'edge':
                ok = (frozenset((a, b)) in edges and m == 0 and not prem)
            elif rule == 'transfer':
                props = [p for p in prem if p['type'] == 'PROP']
                rels = [p for p in prem if p['type'] == 'REL']
                if len(props) == 1 and len(rels) == 1 and len(prem) == 2:
                    # x = c K^k y  and  y^* K^q w = 0   =>   x^* K^(q-k) w = 0
                    for (x, y, k) in prop_orients(props[0]):
                        for (y2, w, q) in rel_orients(rels[0]):
                            if y2 == y and {x, w} == {a, b} and (x != w or a == b) and m == q - k:
                                ok = True
        elif f['type'] == 'PROP':
            k = f['k']
            if rule == 'chain':
                if len(prem) == 2 and all(p['type'] == 'PROP' for p in prem):
                    for (x, y, k1) in prop_orients(prem[0]):
                        for (y2, w, k2) in prop_orients(prem[1]):
                            if y2 == y:
                                for (A, B, KK) in ((x, w, k1 + k2), (w, x, -(k1 + k2))):
                                    if (A, B, KK) == (a, b, k):
                                        ok = True
            elif rule == 'eigen':
                if len(prem) == 1 and prem[0]['type'] == 'PROP':
                    p = prem[0]
                    ok = (vt(p['a']) == vt(p['b']) == a == b and p['k'] != 0 and k in (1, -1))
            elif rule == 'perp':
                if len(prem) == 4 and all(p['type'] == 'REL' for p in prem):
                    bb, cc = vt(f['pair'][0]), vt(f['pair'][1])
                    j = f['j']

                    def pw(x, y):
                        out = set()
                        for p in prem:
                            for (u, v, mm_) in rel_orients(p):
                                if (u, v) == (x, y):
                                    out.add(mm_)
                        return out
                    # need REL(a,bb,m), REL(a,cc,m+j), REL(b,bb,p), REL(b,cc,p+j), k = p - m
                    found = False
                    for m_ in pw(a, bb):
                        if m_ + j not in pw(a, cc):
                            continue
                        for p_ in pw(b, bb):
                            if p_ + j in pw(b, cc) and k == p_ - m_:
                                found = True
                    ind = f['indep']
                    indep_ok = False
                    if ind['kind'] == 'rel':
                        r = facts.get(ind['fact'])
                        indep_ok = (r is not None and r['type'] == 'REL' and bb != cc
                                    and {vt(r['a']), vt(r['b'])} == {bb, cc})
                    elif ind['kind'] == 'distinct_rays':
                        indep_ok = distinct and j == 0 and bb != cc
                        used_distinct = used_distinct or indep_ok
                    ok = found and indep_ok
        if not ok:
            raise AssertionError(f'fact {fid} ({rule}) not justified')
        facts[fid] = f
    return facts, used_distinct


def check_contradiction(cert, facts):
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = facts[c['prop']], facts[c['rel']]
        assert p['type'] == 'PROP' and r['type'] == 'REL'
        assert {vt(p['a']), vt(p['b'])} == {vt(r['a']), vt(r['b'])}
        return False
    if c['rule'] == 'self_orthogonal':
        r = facts[c['fact']]
        assert r['type'] == 'REL' and vt(r['a']) == vt(r['b'])
        return False
    if c['rule'] == 'distinct_rays':
        p = facts[c['fact']]
        assert cert['assumptions'].get('distinct_rays') and p['type'] == 'PROP' and p['k'] == 0
        assert vt(p['a']) != vt(p['b'])
        return True
    raise AssertionError('unknown contradiction')


# ---------------- (2) algebraic certificate, exact evaluation at points
def cscale(g, v):
    return [mul(g, x) for x in v]


def eqv(u, v):
    return all(x == y for x, y in zip(u, v))


def tofrac(x):
    return (Fraction(x[0]), Fraction(x[1]))


def check_algebraic_at(cert, facts, pt, pd=False):
    mode = cert.get('mode', 'B')
    Rf = cert['reference']
    V = {}
    for s in cert['expressions']:
        v = vt(s['v'])
        assert v not in V
        if s['rule'] == 'REF':
            assert v[0] == Rf
            V[v] = [(Fraction(1), Fraction(0)) if k == v[1] else (Fraction(0), Fraction(0)) for k in range(3)]
            continue
        given = [pt.poly(c) for c in s['expr']]
        g = (Fraction(1), Fraction(0))
        for nm in s['removed']:
            assert nm in pt.strict, 'removed factor must be a strictly positive atom'
            g = mul(g, tofrac(pt.atom(nm)))
        if s['rule'] == 'PROPX':
            p = facts[s['prop']]
            assert p['type'] == 'PROP'
            w, k = vt(s['w']), s['k']
            assert (v, w, k) in [(vt(p['a']), vt(p['b']), p['k']), (vt(p['b']), vt(p['a']), -p['k'])]
            M = pt.Mn(k, mode)
            raw = mv([[tofrac(e) for e in row] for row in M], V[w])
        elif s['rule'] == 'CROSS':
            assert len(s['rels']) == 2 and len(s['w']) == 2 and len(s['m']) == 2
            vecs = []
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                r = facts[rid]
                w = vt(w)
                assert r['type'] == 'REL'
                assert (v, w, m) in [(vt(r['a']), vt(r['b']), r['m']), (vt(r['b']), vt(r['a']), r['m'])]
                assert w in V and w != v
                M = pt.Mn(m - 1, mode)
                vecs.append(mv([[tofrac(e) for e in row] for row in M], V[w]))
            raw = [conj(c) for c in cross(vecs[0], vecs[1])]
        else:
            raise AssertionError('rule')
        assert eqv(raw, cscale(g, given)), f'expression for {v} does not match construction'
        V[v] = given
    res = []
    for r in cert['residuals']:
        f = facts[r['rel']]
        a, b, m = vt(r['a']), vt(r['b']), r['m']
        assert f['type'] == 'REL' and (a, b, m) in [(vt(f['a']), vt(f['b']), f['m']), (vt(f['b']), vt(f['a']), f['m'])]
        M = pt.Mn(m - 1, mode)
        raw = hdot(V[a], mv([[tofrac(e) for e in row] for row in M], V[b]))
        g = (Fraction(1), Fraction(0))
        for nm in r['removed']:
            assert nm in pt.strict
            g = mul(g, tofrac(pt.atom(nm)))
        poly = pt.poly(r['poly'])
        assert raw == mul(g, poly), 'residual mismatch'
        res.append(poly)
    ps = cert['positivstellensatz']
    lhs = Fraction(0)
    for mlt in ps['multipliers']:
        lam = pt.poly([[mu, c, '0'] for mu, c in mlt['poly']])
        assert lam[1] == 0
        comp = res[mlt['residual']][0] if mlt['part'] == 're' else res[mlt['residual']][1]
        assert mlt['part'] in ('re', 'im')
        lhs += lam[0] * comp
    rhs = Fraction(0)
    strict = False
    allpos = True
    for t in ps['terms']:
        c = Fraction(t['coef'])
        assert c >= 0
        val = Fraction(1)
        for nm in t['atoms']:
            av = pt.atom(nm)
            assert av[1] == 0
            val *= av[0]
            if pd:
                if nm in pt.strict:
                    allpos = allpos and av[0] > 0
                else:
                    allpos = allpos and av[0] >= 0
        if c > 0 and all(nm in pt.strict for nm in t['atoms']):
            strict = True
        rhs += c * val
    assert strict
    assert lhs == rhs, 'identity fails at a point'
    if pd:
        assert allpos and rhs > 0, 'positivity fails at a PD point'
    return True


def rand_point(rng, phase_fix):
    z = [rng.randint(-R, R) for _ in range(9)]
    if phase_fix:
        z[4] = 0
        z[8] = 0
    return z


def rand_pd_point(rng, phase_fix):
    # X = A A^* + I with Gaussian-integer A; phase-fixed: keep only real X01, X12 by construction
    while True:
        A = [[(rng.randint(-9, 9), rng.randint(-9, 9)) for _ in range(3)] for _ in range(3)]
        Xm = [[Z] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = Z
                for k in range(3):
                    s = add(s, mul(A[i][k], conj(A[j][k])))
                Xm[i][j] = add(s, ONE if i == j else Z)
        z = [Xm[0][0][0], Xm[1][1][0], Xm[2][2][0], Xm[0][1][0], Xm[0][1][1], Xm[0][2][0], Xm[0][2][1],
             Xm[1][2][0], Xm[1][2][1]]
        if phase_fix and (z[4] != 0 or z[8] != 0):
            continue  # reject; rare acceptance is fine with retries below
        return z


def rand_pd_point_pf(rng):
    # PD matrix with real X01, X12 (b01 = b12 = 0): diagonally dominant construction
    while True:
        a01, a02, b02, a12 = (rng.randint(-50, 50) for _ in range(4))
        d0 = abs(a01) + abs(a02) + abs(b02) + rng.randint(1, 50)
        d1 = abs(a01) + abs(a12) + rng.randint(1, 50)
        d2 = abs(a02) + abs(b02) + abs(a12) + rng.randint(1, 50)
        return [d0, d1, d2, a01, 0, a02, b02, a12, 0]


def main(argv):
    cdir, state = argv[0], argv[1]
    tag = argv[2] if len(argv) > 2 else 'P4'
    npts = int(argv[3]) if len(argv) > 3 else 2
    cores = json.load(open(state))['cores']
    rng = random.Random(20261206)
    files = sorted(f for f in os.listdir(cdir) if f.startswith(tag + '_core') and f.endswith('.json'))
    out = []
    seen = set()
    for fn in files:
        cert = json.load(open(os.path.join(cdir, fn)))
        idx = int(fn[len(tag) + 5:-5])
        row = {'file': fn, 'core': idx}
        try:
            assert cert['source'] == {'tag': tag, 'core_index': idx}, 'source/filename mismatch'
            assert idx not in seen
            seen.add(idx)
            assert cert.get('relabeling') is None, 'relabeling present (not handled here)'
            assert cert['P'] == 4
            edges = {frozenset((vt(u), vt(v))) for u, v in cert['edges']}
            want = {frozenset((vt(u), vt(v))) for u, v in cores[idx]}
            assert edges == want, 'edge set differs from saved core'
            for e in edges:
                u, v = tuple(e)
                assert u[0] != v[0]
            facts, used_distinct = check_facts(cert, edges)
            row['distinct_flag'] = bool(cert['assumptions'].get('distinct_rays'))
            row['used_distinct'] = used_distinct
            if cert['method'] == 'combinatorial':
                row['used_distinct'] = check_contradiction(cert, facts) or used_distinct
                row['status'] = 'OK'
            else:
                pf = bool(cert.get('phase_fix'))
                for _ in range(npts):
                    check_algebraic_at(cert, facts, Point(rand_point(rng, pf)))
                zpd = rand_pd_point_pf(rng) if pf else rand_pd_point(rng, False)
                check_algebraic_at(cert, facts, Point(zpd), pd=True)
                deg = 0
                for t in cert['positivstellensatz']['terms']:
                    d = 0
                    for nm in t['atoms']:
                        d += 3 if nm == 'det' else {'d': 1, 'm': 2, 'q': 2, 'n': 4, 'p': 4, 's': 2}[nm[0]]
                    deg = max(deg, d)
                row['rhs_max_degree'] = deg
                row['ps_degree_field'] = cert['positivstellensatz'].get('degree')
                row['mode'] = cert.get('mode', 'B')
                row['reference'] = cert['reference']
                row['phase_fix'] = pf
                row['status'] = 'OK'
            row['method'] = cert['method']
        except Exception as ex:  # noqa: BLE001
            row['status'] = f'FAIL: {type(ex).__name__}: {ex}'
        print(json.dumps(row), flush=True)
        out.append(row)
    ok = sum(r['status'] == 'OK' for r in out)
    print(json.dumps({'checked': len(out), 'ok': ok, 'cores_ok': sorted(r['core'] for r in out if r['status'] == 'OK')}))
    return 0 if ok == len(out) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
