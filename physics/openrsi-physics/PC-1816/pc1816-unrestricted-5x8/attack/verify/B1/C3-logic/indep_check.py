#!/usr/bin/env python3
"""Independent re-check of the PC-1816 core certificates (audit of claim C3). Standard library only.

Written from the certificate *format* and the mathematical statement, without importing or copying
check_certificates.py.  For each certificate:
  * the edge set must equal the saved core named by the file name (and by cert['source']);
  * every fact is re-derived with an independent implementation of the inference rules;
  * combinatorial: the contradiction is re-checked;
  * algebraic: every polynomial identity (expression construction, residual definition,
    Positivstellensatz identity) is checked by exact evaluation at random integer points
    (Schwartz-Zippel; independent 3x3 complex-rational matrix code, no shared polynomial algebra).
    Phase-fixed certificates: expression/residual identities at general points, the final identity
    at points with b01 = b12 = 0.
usage: indep_check.py CORES_JSON TAG CERT_FILES... [--points N] [--seed S]
"""
import json
import os
import random
import sys
from fractions import Fraction as Fr

STRICT_NAMES = {'d0', 'd1', 'd2', 'm01', 'm02', 'm12', 'det', 'q0', 'q1', 'q2', 'n01', 'n02', 'n12',
                'p0', 'p1', 'p2'}


class Cx:
    __slots__ = ('r', 'i')

    def __init__(self, r, i=0):
        self.r = Fr(r)
        self.i = Fr(i)

    def __add__(self, o):
        o = cx(o)
        return Cx(self.r + o.r, self.i + o.i)

    __radd__ = __add__

    def __sub__(self, o):
        o = cx(o)
        return Cx(self.r - o.r, self.i - o.i)

    def __mul__(self, o):
        o = cx(o)
        return Cx(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r)

    __rmul__ = __mul__

    def conj(self):
        return Cx(self.r, -self.i)

    def eq(self, o):
        o = cx(o)
        return self.r == o.r and self.i == o.i

    def __repr__(self):
        return f'({self.r}+{self.i}i)'


def cx(x):
    return x if isinstance(x, Cx) else Cx(x)


ZERO = Cx(0)
ONE = Cx(1)


def mm(A, B):
    return [[sum((A[r][k] * B[k][c] for k in range(3)), ZERO) for c in range(3)] for r in range(3)]


def mv(A, v):
    return [sum((A[r][k] * v[k] for k in range(3)), ZERO) for r in range(3)]


def eye():
    return [[ONE if r == c else ZERO for c in range(3)] for r in range(3)]


def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def adj3(A):
    # adjugate: adj(A) A = det(A) I, computed entrywise as transposed cofactors
    def cof(r, c):
        rs = [i for i in range(3) if i != r]
        cs = [i for i in range(3) if i != c]
        m = A[rs[0]][cs[0]] * A[rs[1]][cs[1]] - A[rs[0]][cs[1]] * A[rs[1]][cs[0]]
        return m if (r + c) % 2 == 0 else ZERO - m
    return [[cof(c, r) for c in range(3)] for r in range(3)]


def herm(x, y):
    return sum((x[k].conj() * y[k] for k in range(3)), ZERO)


def cross(x, y):
    return [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]


class Point:
    def __init__(self, vals):
        self.x = [Fr(v) for v in vals]  # d0 d1 d2 a01 b01 a02 b02 a12 b12
        d0, d1, d2, a01, b01, a02, b02, a12, b12 = self.x
        X = [[Cx(d0), Cx(a01, b01), Cx(a02, b02)],
             [Cx(a01, -b01), Cx(d1), Cx(a12, b12)],
             [Cx(a02, -b02), Cx(a12, -b12), Cx(d2)]]
        self.X = X
        self.A = adj3(X)
        # sanity: adj(X) X = det X I
        dX = det3(X)
        AX = mm(self.A, X)
        for r in range(3):
            for c in range(3):
                assert AX[r][c].eq(dX if r == c else ZERO)
        X2 = mm(X, X)
        A2 = mm(self.A, self.A)

        def pm(M, i, j):
            return M[i][i] * M[j][j] - M[i][j] * M[j][i]
        self.atoms = {'d0': X[0][0], 'd1': X[1][1], 'd2': X[2][2],
                      'm01': pm(X, 0, 1), 'm02': pm(X, 0, 2), 'm12': pm(X, 1, 2), 'det': dX,
                      'q0': X2[0][0], 'q1': X2[1][1], 'q2': X2[2][2],
                      'n01': pm(X2, 0, 1), 'n02': pm(X2, 0, 2), 'n12': pm(X2, 1, 2),
                      'p0': A2[0][0], 'p1': A2[1][1], 'p2': A2[2][2]}
        self.cache = {}

    def atom(self, name):
        if name in self.atoms:
            return self.atoms[name]
        if name.startswith('sq'):
            k = int(name[2:])
            assert 3 <= k <= 8, name
            return Cx(self.x[k] * self.x[k])
        raise ValueError(name)

    def Mpow(self, n, mode):
        """matrix proportional (positive factor) to N^n; mode B: N = X, mode A: N = X^-1."""
        assert mode in ('A', 'B')
        if mode == 'A':
            n = -n
        if n not in self.cache:
            base = self.X if n > 0 else self.A
            M = eye()
            for _ in range(abs(n)):
                M = mm(M, base)
            self.cache[n] = M
        return self.cache[n]

    def poly(self, lst, real_only=False):
        tot = ZERO
        seen = set()
        for item in lst:
            mono = item[0]
            assert len(mono) == 9 and all(isinstance(e, int) and e >= 0 for e in mono), mono
            t = tuple(mono)
            assert t not in seen, 'duplicate monomial'
            seen.add(t)
            re = Fr(item[1])
            im = Fr(item[2]) if len(item) > 2 else Fr(0)
            if real_only:
                assert im == 0
            v = Fr(1)
            for k, e in enumerate(mono):
                if e:
                    v *= self.x[k] ** e
            tot = tot + Cx(re * v, im * v)
        return tot


def V(p):
    return tuple(int(t) for t in p)


class Bad(Exception):
    pass


def req(c, msg):
    if not c:
        raise Bad(msg)


def derive_facts(cert, core_edges):
    """Independent re-derivation.  REL (a,b,m): a* K^m b = 0.  PROP (a,b,k): a = c K^k b, c != 0."""
    P = cert['P']
    dist = bool(cert['assumptions'].get('distinct_rays'))
    E = {frozenset((V(u), V(v))) for u, v in core_edges}
    F = {}
    used_distinct = False
    for f in cert['facts']:
        a, b = V(f['a']), V(f['b'])
        req(f['id'] not in F, 'dup id')
        for w in (a, b):
            req(0 <= w[0] < P and 0 <= w[1] < 3, 'range')
        pr = [F[i] for i in f['premises']]
        t, rule = f['type'], f['rule']
        if t == 'REL':
            m = f['m']
            if rule == 'setting':
                req(a[0] == b[0] and a[1] != b[1] and m == 1, 'setting')
            elif rule == 'edge':
                req(frozenset((a, b)) in E and m == 0, 'edge not in saved core')
            elif rule == 'transfer':
                req(len(pr) == 2, 'transfer arity')
                p, r = pr
                req(p['type'] == 'PROP' and r['type'] == 'REL', 'transfer types')
                ok = False
                # PROP(x,y,k): x = c K^k y.  We need x == a; REL(y, b, q) => a* K^(q-k) b = 0.
                for (x, y, k) in ((V(p['a']), V(p['b']), p['k']), (V(p['b']), V(p['a']), -p['k'])):
                    if x != a:
                        continue
                    ra, rb = V(r['a']), V(r['b'])
                    if {ra, rb} == {y, b} and (ra, rb) in ((y, b), (b, y)) and m == r['m'] - k:
                        ok = True
                req(ok, 'transfer mismatch')
            else:
                raise Bad('unknown REL rule')
        elif t == 'PROP':
            k = f['k']
            if rule == 'chain':
                req(len(pr) == 2, 'chain arity')
                p1, p2 = pr
                req(p1['type'] == 'PROP' and p2['type'] == 'PROP', 'chain types')
                ok = False
                for (x1, y1, k1) in ((V(p1['a']), V(p1['b']), p1['k']), (V(p1['b']), V(p1['a']), -p1['k'])):
                    for (x2, y2, k2) in ((V(p2['a']), V(p2['b']), p2['k']), (V(p2['b']), V(p2['a']), -p2['k'])):
                        if x1 == a and y1 == x2 and y2 == b and k == k1 + k2:
                            ok = True
                req(ok, 'chain mismatch')
            elif rule == 'eigen':
                req(len(pr) == 1, 'eigen arity')
                p1 = pr[0]
                req(p1['type'] == 'PROP' and V(p1['a']) == V(p1['b']) == a == b and p1['k'] != 0 and k == 1,
                    'eigen mismatch')
            elif rule == 'perp':
                req(len(pr) == 4 and all(r['type'] == 'REL' for r in pr), 'perp premises')
                bb, cc = V(f['pair'][0]), V(f['pair'][1])
                j = f['j']

                def pw(r, x, y):
                    ra, rb = V(r['a']), V(r['b'])
                    req({ra, rb} == {x, y} and (ra, rb) in ((x, y), (y, x)), 'perp premise pair')
                    return r['m']
                m = pw(pr[0], a, bb)
                n = pw(pr[1], a, cc)
                p = pw(pr[2], b, bb)
                q = pw(pr[3], b, cc)
                # (K^m a) _|_ bb, K^j cc  and  (K^p b) _|_ bb, K^j cc  with j = n-m = q-p
                req(n - m == j and q - p == j, 'perp j')
                req(k == p - m, 'perp k')
                req(not (a == b and k == 0), 'perp trivial')
                req(bb != cc, 'perp pair equal')
                ind = f['indep']
                if ind['kind'] == 'rel':
                    r = F[ind['fact']]
                    req(r['type'] == 'REL' and {V(r['a']), V(r['b'])} == {bb, cc}, 'indep fact')
                elif ind['kind'] == 'distinct_rays':
                    req(dist and j == 0, 'distinct indep not allowed')
                    used_distinct = True
                else:
                    raise Bad('indep kind')
            else:
                raise Bad('unknown PROP rule')
        else:
            raise Bad('type')
        F[f['id']] = f
    return F, used_distinct


def check_contradiction(cert, F):
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = F[c['prop']], F[c['rel']]
        req(p['type'] == 'PROP' and r['type'] == 'REL', 'contra types')
        req({V(p['a']), V(p['b'])} == {V(r['a']), V(r['b'])}, 'contra pair')
        return False
    if c['rule'] == 'self_orthogonal':
        r = F[c['fact']]
        req(r['type'] == 'REL' and V(r['a']) == V(r['b']), 'self orth')
        return False
    if c['rule'] == 'distinct_rays':
        p = F[c['fact']]
        req(cert['assumptions'].get('distinct_rays') and p['type'] == 'PROP' and p['k'] == 0
            and V(p['a']) != V(p['b']), 'distinct contra')
        return True
    raise Bad('contra rule')


def rel_orient(f, a, b, m):
    fa, fb = V(f['a']), V(f['b'])
    return f['type'] == 'REL' and f['m'] == m and ((fa, fb) == (a, b) or (fa, fb) == (b, a))


def prop_orient(f, v, w, k):
    fa, fb = V(f['a']), V(f['b'])
    return f['type'] == 'PROP' and (((fa, fb) == (v, w) and f['k'] == k) or ((fa, fb) == (w, v) and f['k'] == -k))


def check_algebraic_at(cert, F, pt, final_identity=True):
    R = cert['reference']
    mode = cert.get('mode', 'B')
    req(0 <= R < cert['P'], 'ref')
    Vx = {}
    for s in cert['expressions']:
        v = V(s['v'])
        req(v not in Vx, 'expr twice')
        if s['rule'] == 'REF':
            req(v[0] == R, 'REF outside reference setting')
            Vx[v] = [ONE if i == v[1] else ZERO for i in range(3)]
            continue
        req(all(nm in STRICT_NAMES for nm in s['removed']), 'removed atom not strict')
        g = ONE
        for nm in s['removed']:
            g = g * pt.atom(nm)
        given = [pt.poly(c) for c in s['expr']]
        if s['rule'] == 'PROPX':
            w, k = V(s['w']), s['k']
            req(prop_orient(F[s['prop']], v, w, k), 'PROPX orientation')
            req(w in Vx, 'PROPX source')
            raw = mv(pt.Mpow(k, mode), Vx[w])
        elif s['rule'] == 'CROSS':
            req(len(s['rels']) == 2 and len(s['w']) == 2 and len(s['m']) == 2, 'CROSS arity')
            vecs = []
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                w = V(w)
                req(w != v and w in Vx, 'CROSS source')
                req(rel_orient(F[rid], v, w, m), 'CROSS relation')
                vecs.append(mv(pt.Mpow(m - 1, mode), Vx[w]))
            raw = [c.conj() for c in cross(vecs[0], vecs[1])]
        else:
            raise Bad('expr rule')
        for i in range(3):
            req(raw[i].eq(g * given[i]), f'expression {v} identity fails at point')
        Vx[v] = given
    res = []
    for r in cert['residuals']:
        a, b, m = V(r['a']), V(r['b']), r['m']
        req(rel_orient(F[r['rel']], a, b, m), 'residual relation')
        req(a in Vx and b in Vx, 'residual vertex')
        req(all(nm in STRICT_NAMES for nm in r['removed']), 'residual removed atom')
        g = ONE
        for nm in r['removed']:
            g = g * pt.atom(nm)
        raw = herm(Vx[a], mv(pt.Mpow(m - 1, mode), Vx[b]))
        val = pt.poly(r['poly'])
        req(raw.eq(g * val), 'residual identity fails at point')
        res.append(val)
    if not final_identity:
        return
    ps = cert['positivstellensatz']
    lhs = Fr(0)
    for ml in ps['multipliers']:
        k = ml['residual']
        req(0 <= k < len(res), 'mult index')
        lam = pt.poly([[mu, c, '0'] for mu, c in ml['poly']], real_only=True)
        comp = res[k].r if ml['part'] == 're' else (res[k].i if ml['part'] == 'im' else None)
        req(comp is not None, 'part')
        lhs += lam.r * comp
    rhs = Fr(0)
    strict = False
    for t in ps['terms']:
        c = Fr(t['coef'])
        req(c >= 0, 'negative coef')
        v = Cx(1)
        for nm in t['atoms']:
            v = v * pt.atom(nm)
        req(v.i == 0, 'term not real')
        if c > 0 and all(nm in STRICT_NAMES for nm in t['atoms']):
            strict = True
        rhs += c * v.r
    req(strict, 'no strict term')
    req(lhs == rhs, f'Positivstellensatz identity fails at point (lhs-rhs={float(lhs - rhs):.3e})')


def main(argv):
    cores_path, tag = argv[0], argv[1]
    files = [a for a in argv[2:] if not a.startswith('--')]
    npts = 3
    seed = 12345
    if '--points' in argv:
        npts = int(argv[argv.index('--points') + 1])
    if '--seed' in argv:
        seed = int(argv[argv.index('--seed') + 1])
    files = [f for f in files if f.endswith('.json')]
    cores = json.load(open(cores_path))['cores']
    rng = random.Random(seed)
    out = []
    for fn in files:
        cert = json.load(open(fn))
        base = os.path.basename(fn)
        row = {'file': base}
        try:
            k = int(base.split('_core')[1][:3])
            req(base.startswith(tag + '_core'), 'tag in filename')
            req(cert['source']['tag'] == tag and cert['source']['core_index'] == k, 'source mismatch')
            req('relabeling' not in cert, 'relabeling present (not handled here)')
            saved = {frozenset((V(u), V(v))) for u, v in cores[k]}
            have = {frozenset((V(u), V(v))) for u, v in cert['edges']}
            req(saved == have, 'edge set differs from saved core')
            F, used_d = derive_facts(cert, cores[k])
            if cert['method'] == 'combinatorial':
                used_d = check_contradiction(cert, F) or used_d
            elif cert['method'] == 'algebraic':
                for _ in range(npts):
                    vals = [rng.randint(-10 ** 6, 10 ** 6) for _ in range(9)]
                    check_algebraic_at(cert, F, Point(vals), final_identity=not cert.get('phase_fix'))
                    if cert.get('phase_fix'):
                        vals[4] = 0
                        vals[8] = 0
                        check_algebraic_at(cert, F, Point(vals), final_identity=True)
            else:
                raise Bad('method')
            row.update(status='OK', method=cert['method'], flag_distinct=bool(cert['assumptions'].get('distinct_rays')),
                       uses_distinct=used_d, phase_fix=bool(cert.get('phase_fix')), core=k,
                       settings=len({u[0] for e in cores[k] for u in e}))
        except (Bad, KeyError, ValueError, AssertionError, IndexError, TypeError) as ex:
            row.update(status=f'FAIL: {type(ex).__name__}: {ex}')
        print(json.dumps(row), flush=True)
        out.append(row)
    nok = sum(r['status'] == 'OK' for r in out)
    print(json.dumps({'checked': len(out), 'ok': nok, 'failed': len(out) - nok}))
    return 0 if nok == len(out) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
