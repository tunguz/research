#!/usr/bin/env python3
"""Independent re-check (written for the C1 audit; shares no code with check_certificates.py).

* Facts (combinatorial rules) are re-derived with this file's own rule implementation.
* Algebraic certificates are checked by exact evaluation (Fractions, Gaussian rationals) at random
  rational points: vertex-expression identities raw == g * given, residual identities, and the
  Positivstellensatz identity (on b01 = b12 = 0 for phase-fixed certificates).  A nonzero polynomial
  of degree <= 40 vanishes at a random point with coordinates p/q (|p| <= 10^6, q <= 10^6) with
  negligible probability (Schwartz-Zippel), so passing at several points is overwhelming evidence
  that the stated polynomial identities hold.
* Also: edge set of each certificate == saved core (no relabeling present), nonnegativity of
  coefficients, presence of a strictly positive term, allowed atoms only.
usage: indep_check.py CERT.json [...] --cores TAG=STATE.json ...
"""
import json
import random
import sys
from fractions import Fraction as F


# ---------- Gaussian rationals as (re, im) tuples
def cadd(x, y): return (x[0] + y[0], x[1] + y[1])
def csub(x, y): return (x[0] - y[0], x[1] - y[1])
def cmul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def cconj(x): return (x[0], -x[1])
ZERO, ONE = (F(0), F(0)), (F(1), F(0))


def mat_mul(A, B):
    return [[cadd(cadd(cmul(A[r][0], B[0][c]), cmul(A[r][1], B[1][c])), cmul(A[r][2], B[2][c])) for c in range(3)]
            for r in range(3)]


def mat_vec(A, v):
    return [cadd(cadd(cmul(A[r][0], v[0]), cmul(A[r][1], v[1])), cmul(A[r][2], v[2])) for r in range(3)]


def det2(a, b, c, d):
    return csub(cmul(a, d), cmul(b, c))


def adjugate(A):
    # adj[r][c] = (-1)^(r+c) * minor(A without row c, column r)
    out = [[None] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rows = [i for i in range(3) if i != c]
            cols = [j for j in range(3) if j != r]
            m = det2(A[rows[0]][cols[0]], A[rows[0]][cols[1]], A[rows[1]][cols[0]], A[rows[1]][cols[1]])
            out[r][c] = m if (r + c) % 2 == 0 else (-m[0], -m[1])
    return out


def mpow(A, n):
    """A^n for n >= 0 (identity for 0), adj(A)^|n| for n < 0."""
    I3 = [[ONE if r == c else ZERO for c in range(3)] for r in range(3)]
    if n == 0:
        return I3
    base = A if n > 0 else adjugate(A)
    R = I3
    for _ in range(abs(n)):
        R = mat_mul(R, base)
    return R


def cross_conj(x, y):
    c = [csub(cmul(x[1], y[2]), cmul(x[2], y[1])),
         csub(cmul(x[2], y[0]), cmul(x[0], y[2])),
         csub(cmul(x[0], y[1]), cmul(x[1], y[0]))]
    return [cconj(t) for t in c]


def herm(x, y):
    s = ZERO
    for k in range(3):
        s = cadd(s, cmul(cconj(x[k]), y[k]))
    return s


def evalpoly(lst, pt):
    s = ZERO
    for item in lst:
        m = item[0]
        a = F(item[1])
        b = F(item[2]) if len(item) > 2 else F(0)
        mon = F(1)
        for k, e in enumerate(m):
            if e:
                mon *= pt[k] ** e
        s = cadd(s, (a * mon, b * mon))
    return s


def Xmat(pt):
    d0, d1, d2, a01, b01, a02, b02, a12, b12 = [(v, F(0)) for v in pt]
    e01 = (pt[3], pt[4]); e02 = (pt[5], pt[6]); e12 = (pt[7], pt[8])
    return [[(pt[0], F(0)), e01, e02], [cconj(e01), (pt[1], F(0)), e12], [cconj(e02), cconj(e12), (pt[2], F(0))]]


def atom_value(name, X):
    X2 = mat_mul(X, X)
    A = adjugate(X)
    A2 = mat_mul(A, A)
    def pm(M, i, j): return det2(M[i][i], M[i][j], M[j][i], M[j][j])
    tbl = {'d0': X[0][0], 'd1': X[1][1], 'd2': X[2][2],
           'm01': pm(X, 0, 1), 'm02': pm(X, 0, 2), 'm12': pm(X, 1, 2),
           'det': cadd(cadd(cmul(X[0][0], A[0][0]), cmul(X[0][1], A[1][0])), cmul(X[0][2], A[2][0])),
           'q0': X2[0][0], 'q1': X2[1][1], 'q2': X2[2][2],
           'n01': pm(X2, 0, 1), 'n02': pm(X2, 0, 2), 'n12': pm(X2, 1, 2),
           'p0': A2[0][0], 'p1': A2[1][1], 'p2': A2[2][2]}
    return tbl


STRICT = {'d0', 'd1', 'd2', 'm01', 'm02', 'm12', 'det', 'q0', 'q1', 'q2', 'n01', 'n02', 'n12', 'p0', 'p1', 'p2'}


def atom(name, pt, tbl):
    if name in STRICT:
        return tbl[name]
    assert name.startswith('sq') and 3 <= int(name[2:]) <= 8, name
    v = pt[int(name[2:])]
    return (v * v, F(0))


def gprod(names, pt, tbl):
    g = ONE
    for nm in names:
        assert nm in STRICT, f'removed factor {nm} is not a strictly positive atom'
        g = cmul(g, tbl[nm])
    return g


# ---------- facts (own implementation of the rules)
def vt(x): return (int(x[0]), int(x[1]))


def check_facts(c):
    edges = {frozenset((vt(u), vt(v))) for u, v in c['edges']}
    assert not c['assumptions'].get('distinct_rays'), 'distinct rays used'
    rel, prop, byid = {}, {}, {}
    for f in c['facts']:
        a, b = vt(f['a']), vt(f['b'])
        for p in f['premises']:
            assert p in byid, 'premise missing'
        r = f['rule']
        if f['type'] == 'REL':
            m = f['m']
            if r == 'setting':
                assert a[0] == b[0] and a != b and m == 1
            elif r == 'edge':
                assert m == 0 and frozenset((a, b)) in edges and a[0] != b[0]
            elif r == 'transfer':
                P_, R_ = [byid[i] for i in f['premises']]
                assert P_['type'] == 'PROP' and R_['type'] == 'REL'
                # PROP(x,y,k): x = c K^k y.  REL(y,z,q) => REL(x,z,q-k)
                ok = False
                for (x, y, k) in [(vt(P_['a']), vt(P_['b']), P_['k']), (vt(P_['b']), vt(P_['a']), -P_['k'])]:
                    for (y2, z, q) in [(vt(R_['a']), vt(R_['b']), R_['m']), (vt(R_['b']), vt(R_['a']), R_['m'])]:
                        if y2 == y and {x, z} == {a, b} and m == q - k:
                            ok = True
                assert ok, f"transfer {f['id']}"
            else:
                raise AssertionError('rule')
        else:
            k = f['k']
            if r == 'chain':
                P1, P2 = [byid[i] for i in f['premises']]
                ok = False
                for (x, y, k1) in [(vt(P1['a']), vt(P1['b']), P1['k']), (vt(P1['b']), vt(P1['a']), -P1['k'])]:
                    for (y2, z, k2) in [(vt(P2['a']), vt(P2['b']), P2['k']), (vt(P2['b']), vt(P2['a']), -P2['k'])]:
                        if y2 == y and ((x, z, k1 + k2) == (a, b, k) or (z, x, -(k1 + k2)) == (a, b, k)):
                            ok = True
                assert ok, 'chain'
            elif r == 'eigen':
                (P1,) = [byid[i] for i in f['premises']]
                assert P1['type'] == 'PROP' and vt(P1['a']) == vt(P1['b']) == a == b and P1['k'] != 0 and k == 1
            elif r == 'perp':
                # K^m a ⊥ bb, K^m a ⊥ K^j cc ; K^p d ⊥ bb, K^p d ⊥ K^j cc ; bb, K^j cc independent => a = c K^(p-m) d
                rs = [byid[i] for i in f['premises']]
                assert all(x['type'] == 'REL' for x in rs)
                bb, cc = vt(f['pair'][0]), vt(f['pair'][1])
                j = f['j']
                def pw(x, u, w):
                    s = {vt(x['a']), vt(x['b'])}
                    assert s == {u, w} and (u != w), 'perp premise pair'
                    return x['m']
                m = pw(rs[0], a, bb); n = pw(rs[1], a, cc); p = pw(rs[2], b, bb); q = pw(rs[3], b, cc)
                assert n == m + j and q == p + j and k == p - m and not (a == b and k == 0)
                ind = f['indep']
                assert ind['kind'] == 'rel' and bb != cc
                r0 = byid[ind['fact']]
                assert r0['type'] == 'REL' and {vt(r0['a']), vt(r0['b'])} == {bb, cc}
            else:
                raise AssertionError('rule')
        assert f['id'] not in byid
        byid[f['id']] = f
    return byid


def check_contra(c, byid):
    ct = c['contradiction']
    if ct['rule'] == 'positivity':
        p, r = byid[ct['prop']], byid[ct['rel']]
        assert p['type'] == 'PROP' and r['type'] == 'REL'
        assert {vt(p['a']), vt(p['b'])} == {vt(r['a']), vt(r['b'])}
    elif ct['rule'] == 'self_orthogonal':
        r = byid[ct['fact']]
        assert r['type'] == 'REL' and vt(r['a']) == vt(r['b'])
    else:
        raise AssertionError('contradiction rule ' + ct['rule'])


def rnd(rng):
    return F(rng.randint(-10 ** 6, 10 ** 6), rng.randint(1, 10 ** 6))


def check_algebraic(c, byid, npts=5, seed=1):
    rng = random.Random(seed)
    mode = c.get('mode', 'B')
    R = c['reference']
    sgn = 1 if mode == 'B' else -1
    for t in range(npts):
        pt = [rnd(rng) for _ in range(9)]
        X = Xmat(pt)
        tbl = atom_value(None, X)
        V = {}
        for s in c['expressions']:
            v = vt(s['v'])
            assert v not in V
            if s['rule'] == 'REF':
                assert v[0] == R
                V[v] = [ONE if k == v[1] else ZERO for k in range(3)]
                continue
            g = gprod(s['removed'], pt, tbl)
            given = [evalpoly(e, pt) for e in s['expr']]
            if s['rule'] == 'PROPX':
                p = byid[s['prop']]
                assert p['type'] == 'PROP'
                w, k = vt(s['w']), s['k']
                assert (v, w, k) in [(vt(p['a']), vt(p['b']), p['k']), (vt(p['b']), vt(p['a']), -p['k'])]
                raw = mat_vec(mpow(X, sgn * k), V[w])
            elif s['rule'] == 'CROSS':
                vecs = []
                for rid, w, m in zip(s['rels'], s['w'], s['m']):
                    r = byid[rid]
                    w = vt(w)
                    assert r['type'] == 'REL' and {vt(r['a']), vt(r['b'])} == {v, w} and r['m'] == m and w != v
                    vecs.append(mat_vec(mpow(X, sgn * (m - 1)), V[w]))
                raw = cross_conj(vecs[0], vecs[1])
            else:
                raise AssertionError('expr rule')
            for kk in range(3):
                assert raw[kk] == cmul(g, given[kk]), f'expression {v} mismatch'
            V[v] = given
        res = []
        for r in c['residuals']:
            f = byid[r['rel']]
            a, b, m = vt(r['a']), vt(r['b']), r['m']
            assert f['type'] == 'REL' and {vt(f['a']), vt(f['b'])} == {a, b} and f['m'] == m
            raw = herm(V[a], mat_vec(mpow(X, sgn * (m - 1)), V[b]))
            poly = evalpoly(r['poly'], pt)
            assert raw == cmul(gprod(r['removed'], pt, tbl), poly), 'residual mismatch'
        # PS identity at a point of the phase-fixed subspace if flagged
        pt2 = list(pt)
        if c.get('phase_fix'):
            pt2[4] = F(0); pt2[8] = F(0)
        X2 = Xmat(pt2)
        tbl2 = atom_value(None, X2)
        resvals = [evalpoly(r['poly'], pt2) for r in c['residuals']]
        ps = c['positivstellensatz']
        lhs = F(0)
        for mlt in ps['multipliers']:
            lam = evalpoly([[mu, cf, '0'] for mu, cf in mlt['poly']], pt2)
            assert lam[1] == 0
            comp = resvals[mlt['residual']][0] if mlt['part'] == 're' else resvals[mlt['residual']][1]
            assert mlt['part'] in ('re', 'im')
            lhs += lam[0] * comp
        rhs = F(0)
        strict = False
        for term in ps['terms']:
            cf = F(term['coef'])
            assert cf >= 0
            tv = ONE
            for nm in term['atoms']:
                tv = cmul(tv, atom(nm, pt2, tbl2))
            assert tv[1] == 0
            rhs += cf * tv[0]
            if cf > 0 and all(nm in STRICT for nm in term['atoms']):
                strict = True
        assert strict, 'no strict term'
        assert lhs == rhs, f'PS identity fails at point {t}'
    return True


def main(argv):
    files, cores = [], {}
    it = iter(argv)
    for a in it:
        if a == '--cores':
            tag, path = next(it).split('=', 1)
            cores[tag] = json.load(open(path))['cores']
        else:
            files.append(a)
    ok = 0
    for fn in files:
        c = json.load(open(fn))
        src = c['source']
        assert c.get('relabeling') is None
        saved = cores[src['tag']][src['core_index']]
        assert {frozenset((vt(u), vt(v))) for u, v in saved} == {frozenset((vt(u), vt(v))) for u, v in c['edges']}, 'edges'
        byid = check_facts(c)
        if c['method'] == 'combinatorial':
            check_contra(c, byid)
        else:
            check_algebraic(c, byid)
        used_edges = sorted({tuple(sorted((vt(f['a']), vt(f['b'])))) for f in c['facts'] if f['rule'] == 'edge'})
        print(f"{fn.split('/')[-1]}: {c['method']} OK (edges in set {len(c['edges'])}, edge facts used {len(used_edges)})",
              flush=True)
        ok += 1
    print(json.dumps({'checked': len(files), 'ok': ok}))


if __name__ == '__main__':
    main(sys.argv[1:])
