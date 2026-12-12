#!/usr/bin/env python3
"""Independent exact re-checker for the B1 core-unrealizability certificates (claim C5).

Written from the mathematical statement only (not from check_certificates.py's code):

  Realization of a core on P settings: K Hermitian positive definite (3x3) and nonzero
  vectors v_{x,i} in C^3 with v_{x,i}^* K v_{x,j} = 0 (i != j) and u^* w = 0 for each edge.

  Facts: REL(a,b,m) <=> a^* K^m b = 0 ; PROP(a,b,k) <=> a = c K^k b for some c != 0.

  Algebraic certificates: coordinates in a K-orthonormal basis B of the reference setting R
  (B^* K B = I).  Then a^* K^m b = a_c^* N^(m-1) b_c with N = B^-1 K B = B^* K^2 B Hermitian PD,
  and K^n acts on coordinates as N^n.  X = N (mode B) or X = N^-1 (mode A).
  A complex polynomial in the 9 real variables is stored as a pair (re, im) of sympy sparse
  polynomials over QQ (all variables are real, so conj(p) = (re, -im)).

Exactness: all arithmetic is in QQ via sympy.polys.rings; no floating point is used in the check.
"""
import json
import os
import sys
from fractions import Fraction

from sympy import QQ
from sympy.polys.rings import ring

RING, *G = ring('d0 d1 d2 a01 b01 a02 b02 a12 b12', QQ)
d0, d1, d2, a01, b01, a02, b02, a12, b12 = G
ZERO = RING(0)
ONE = RING(1)


class Bad(Exception):
    pass


def req(c, msg):
    if not c:
        raise Bad(msg)


# ---------------- complex polynomial pairs
def cadd(p, q):
    return (p[0] + q[0], p[1] + q[1])


def csub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def cmul(p, q):
    return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def cconj(p):
    return (p[0], -p[1])


def cscale_real(p, r):
    return (p[0] * r, p[1] * r)


def ciszero(p):
    return p[0] == 0 and p[1] == 0


CZ = (ZERO, ZERO)
C1 = (ONE, ZERO)

# Hermitian matrix X: upper triangle entries a_ij + i b_ij
XM = [[(d0, ZERO), (a01, b01), (a02, b02)],
      [(a01, -b01), (d1, ZERO), (a12, b12)],
      [(a02, -b02), (a12, -b12), (d2, ZERO)]]


def mat_mul(A, B):
    return [[cadd(cadd(cmul(A[i][0], B[0][j]), cmul(A[i][1], B[1][j])), cmul(A[i][2], B[2][j]))
             for j in range(3)] for i in range(3)]


def mat_vec(A, v):
    return [cadd(cadd(cmul(A[i][0], v[0]), cmul(A[i][1], v[1])), cmul(A[i][2], v[2])) for i in range(3)]


def det2(A, r, s, c, d):
    return csub(cmul(A[r][c], A[s][d]), cmul(A[r][d], A[s][c]))


def adjugate(A):
    # adj(A)[j][i] = cofactor(i, j)
    out = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != i]
            cols = [c for c in range(3) if c != j]
            cof = det2(A, rows[0], rows[1], cols[0], cols[1])
            if (i + j) % 2:
                cof = (-cof[0], -cof[1])
            out[j][i] = cof
    return out


ADJ = adjugate(XM)
DETC = cadd(cadd(cmul(XM[0][0], ADJ[0][0]), cmul(XM[0][1], ADJ[1][0])), cmul(XM[0][2], ADJ[2][0]))
# sanity: X * adj(X) = det * I
_prod = mat_mul(XM, ADJ)
for _i in range(3):
    for _j in range(3):
        _want = DETC if _i == _j else CZ
        assert ciszero(csub(_prod[_i][_j], _want))
assert DETC[1] == 0
X2 = mat_mul(XM, XM)
ADJ2 = mat_mul(ADJ, ADJ)


def realpart_checked(p, name):
    assert p[1] == 0, name
    return p[0]


# positive atoms (strictly positive for every Hermitian PD X)
POS = {
    'd0': d0, 'd1': d1, 'd2': d2,
    'm01': realpart_checked(det2(XM, 0, 1, 0, 1), 'm01'),
    'm02': realpart_checked(det2(XM, 0, 2, 0, 2), 'm02'),
    'm12': realpart_checked(det2(XM, 1, 2, 1, 2), 'm12'),
    'det': DETC[0],
    'q0': realpart_checked(X2[0][0], 'q0'), 'q1': realpart_checked(X2[1][1], 'q1'),
    'q2': realpart_checked(X2[2][2], 'q2'),
    'n01': realpart_checked(det2(X2, 0, 1, 0, 1), 'n01'),
    'n02': realpart_checked(det2(X2, 0, 2, 0, 2), 'n02'),
    'n12': realpart_checked(det2(X2, 1, 2, 1, 2), 'n12'),
    'p0': realpart_checked(ADJ2[0][0], 'p0'), 'p1': realpart_checked(ADJ2[1][1], 'p1'),
    'p2': realpart_checked(ADJ2[2][2], 'p2'),
}
# nonnegative atoms: squares of off-diagonal real coordinates (variables 3..8)
NONNEG = {f'sq{k}': G[k] ** 2 for k in range(3, 9)}

_powcache = {}


def matpow_signed(n):
    """Matrix proportional (positive factor) to X^n: X^n for n>=0, adj(X)^|n| for n<0."""
    if n in _powcache:
        return _powcache[n]
    if n == 0:
        M = [[C1 if i == j else CZ for j in range(3)] for i in range(3)]
    else:
        base = XM if n > 0 else ADJ
        M = base
        for _ in range(abs(n) - 1):
            M = mat_mul(M, base)
    _powcache[n] = M
    return M


def K_power_coords(n, mode):
    """Coordinate matrix of K^n up to a positive scalar: K acts as N = X (B) or X^-1 (A)."""
    if mode == 'B':
        return matpow_signed(n)
    if mode == 'A':
        return matpow_signed(-n)
    raise Bad('mode')


def load_cpoly(terms):
    re = {}
    im = {}
    for t in terms:
        mono = tuple(int(e) for e in t[0])
        req(len(mono) == 9 and all(e >= 0 for e in mono), 'monomial')
        cr = Fraction(t[1])
        ci = Fraction(t[2]) if len(t) > 2 else Fraction(0)
        if cr:
            re[mono] = re.get(mono, Fraction(0)) + cr
        if ci:
            im[mono] = im.get(mono, Fraction(0)) + ci
    return (RING({m: QQ(c.numerator, c.denominator) for m, c in re.items() if c}),
            RING({m: QQ(c.numerator, c.denominator) for m, c in im.items() if c}))


def load_rpoly(terms):
    d = {}
    for t in terms:
        mono = tuple(int(e) for e in t[0])
        req(len(mono) == 9 and all(e >= 0 for e in mono), 'monomial')
        c = Fraction(t[1])
        req(len(t) == 2 or Fraction(t[2]) == 0, 'multiplier must have real coefficients')
        d[mono] = d.get(mono, Fraction(0)) + c
    return RING({m: QQ(c.numerator, c.denominator) for m, c in d.items() if c})


def pos_product(names):
    p = ONE
    for nm in names:
        req(nm in POS, f'not a strictly positive atom: {nm}')
        p = p * POS[nm]
    return p


def phasefix(p):
    """Evaluate a real polynomial at b01 = b12 = 0 (variables 4 and 8)."""
    return RING({m: c for m, c in p.terms() if m[4] == 0 and m[8] == 0})


def V_(x):
    return (int(x[0]), int(x[1]))


# ---------------- facts
def derive_facts(cert):
    P = int(cert['P'])
    distinct = bool(cert.get('assumptions', {}).get('distinct_rays', False))
    req(cert.get('assumptions', {}).get('schmidt_rank', 3) == 3, 'schmidt rank')

    def valid(v):
        return 0 <= v[0] < P and 0 <= v[1] < 3

    edges = set()
    for e in cert['edges']:
        u, w = V_(e[0]), V_(e[1])
        req(valid(u) and valid(w) and u != w, 'edge vertex')
        edges.add(frozenset([u, w]))
    F = {}
    for f in cert['facts']:
        fid = f['id']
        req(fid not in F, 'dup id')
        a, b = V_(f['a']), V_(f['b'])
        req(valid(a) and valid(b), 'vertex range')
        prem = f['premises']
        for q in prem:
            req(q in F, f'premise {q} of {fid} not established earlier')
        rule = f['rule']
        typ = f['type']
        if typ == 'REL':
            m = int(f['m'])
            if rule == 'setting':
                req(len(prem) == 0 and a[0] == b[0] and a[1] != b[1] and m == 1, 'setting')
            elif rule == 'edge':
                req(len(prem) == 0 and frozenset([a, b]) in edges and m == 0, 'edge')
            elif rule == 'transfer':
                req(len(prem) == 2, 'transfer arity')
                pp, rr = F[prem[0]], F[prem[1]]
                req(pp['type'] == 'PROP' and rr['type'] == 'REL', 'transfer types')
                # PROP(x,y,k): x = c K^k y  <=> y = c' K^-k x.  REL(y,z,q) symmetric.
                ok = False
                for (x, y, k) in props_oriented(pp):
                    for (yy, z, q) in rels_oriented(rr):
                        if yy != y:
                            continue
                        # conclusion REL(x, z, q - k), symmetric in its two vertices
                        if frozenset([x, z]) == frozenset([a, b]) and m == q - k:
                            ok = True
                req(ok, f'transfer {fid}')
            else:
                raise Bad(f'unknown REL rule {rule}')
        elif typ == 'PROP':
            k = int(f['k'])
            if rule == 'chain':
                req(len(prem) == 2, 'chain arity')
                p1, p2 = F[prem[0]], F[prem[1]]
                req(p1['type'] == 'PROP' and p2['type'] == 'PROP', 'chain types')
                ok = False
                for (x, y, k1) in props_oriented(p1):
                    for (y2, z, k2) in props_oriented(p2):
                        if y2 == y and ((x, z, k1 + k2) == (a, b, k) or (z, x, -(k1 + k2)) == (a, b, k)):
                            ok = True
                req(ok, f'chain {fid}')
            elif rule == 'eigen':
                req(len(prem) == 1, 'eigen arity')
                p1 = F[prem[0]]
                req(p1['type'] == 'PROP' and V_(p1['a']) == V_(p1['b']) == a == b and int(p1['k']) != 0
                    and k in (1, -1), f'eigen {fid}')
            elif rule == 'perp':
                req(len(prem) == 4, 'perp arity')
                rs = [F[q] for q in prem]
                req(all(r['type'] == 'REL' for r in rs), 'perp types')
                bb, cc = V_(f['pair'][0]), V_(f['pair'][1])
                req(bb != cc, 'perp pair equal')
                j = int(f['j'])
                # need: REL(a,bb,m1), REL(a,cc,m1+j), REL(b,bb,p1), REL(b,cc,p1+j); then PROP(a,b,p1-m1)
                m1 = pair_exp(rs[0], a, bb)
                n1 = pair_exp(rs[1], a, cc)
                p1 = pair_exp(rs[2], b, bb)
                q1 = pair_exp(rs[3], b, cc)
                req(None not in (m1, n1, p1, q1), f'perp {fid} premise vertices')
                req(n1 - m1 == j and q1 - p1 == j and k == p1 - m1, f'perp {fid} exponents')
                req(not (a == b and k == 0), 'trivial perp')
                ind = f['indep']
                if ind['kind'] == 'rel':
                    r = F.get(ind['fact'])
                    req(r is not None and r['type'] == 'REL'
                        and frozenset([V_(r['a']), V_(r['b'])]) == frozenset([bb, cc]), 'indep rel')
                elif ind['kind'] == 'distinct_rays':
                    req(distinct and j == 0, 'indep distinct')
                else:
                    raise Bad('indep kind')
            else:
                raise Bad(f'unknown PROP rule {rule}')
        else:
            raise Bad('fact type')
        F[fid] = f
    return F


def props_oriented(f):
    a, b, k = V_(f['a']), V_(f['b']), int(f['k'])
    return [(a, b, k), (b, a, -k)]


def rels_oriented(f):
    a, b, m = V_(f['a']), V_(f['b']), int(f['m'])
    return [(a, b, m), (b, a, m)]


def pair_exp(f, x, y):
    if frozenset([V_(f['a']), V_(f['b'])]) == frozenset([x, y]) and x != y:
        return int(f['m'])
    return None


def check_combinatorial(cert, F):
    c = cert['contradiction']
    rule = c['rule']
    if rule == 'positivity':
        p, r = F[c['prop']], F[c['rel']]
        req(p['type'] == 'PROP' and r['type'] == 'REL', 'positivity types')
        req(frozenset([V_(p['a']), V_(p['b'])]) == frozenset([V_(r['a']), V_(r['b'])]), 'positivity pair')
    elif rule == 'self_orthogonal':
        r = F[c['fact']]
        req(r['type'] == 'REL' and V_(r['a']) == V_(r['b']), 'self orth')
    elif rule == 'distinct_rays':
        p = F[c['fact']]
        req(cert['assumptions'].get('distinct_rays') and p['type'] == 'PROP' and int(p['k']) == 0
            and V_(p['a']) != V_(p['b']), 'distinct contradiction')
    else:
        raise Bad('contradiction rule')


def check_algebraic(cert, F):
    P = int(cert['P'])
    R = int(cert['reference'])
    req(0 <= R < P, 'reference')
    mode = cert.get('mode', 'B')
    req(mode in ('A', 'B'), 'mode')
    Vx = {}
    for s in cert['expressions']:
        v = V_(s['v'])
        req(0 <= v[0] < P and 0 <= v[1] < 3, 'expr vertex')
        req(v not in Vx, 'expr twice')
        if s['rule'] == 'REF':
            req(v[0] == R, 'REF not in reference setting')
            Vx[v] = [C1 if t == v[1] else CZ for t in range(3)]
            continue
        given = [load_cpoly(comp) for comp in s['expr']]
        req(len(given) == 3, 'expr length')
        g = pos_product(s.get('removed', []))
        if s['rule'] == 'PROPX':
            p = F[s['prop']]
            req(p['type'] == 'PROP', 'PROPX type')
            w, k = V_(s['w']), int(s['k'])
            req((v, w, k) in props_oriented(p), 'PROPX orientation')
            req(w in Vx, 'PROPX source not yet defined')
            raw = mat_vec(K_power_coords(k, mode), Vx[w])
        elif s['rule'] == 'CROSS':
            req(len(s['rels']) == 2 and len(s['w']) == 2 and len(s['m']) == 2, 'CROSS arity')
            vecs = []
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                r = F[rid]
                w, m = V_(w), int(m)
                req(r['type'] == 'REL' and frozenset([V_(r['a']), V_(r['b'])]) == frozenset([v, w])
                    and int(r['m']) == m and v != w, 'CROSS relation')
                req(w in Vx, 'CROSS source not yet defined')
                vecs.append(mat_vec(K_power_coords(m - 1, mode), Vx[w]))
            x, y = vecs
            cr = [csub(cmul(x[1], y[2]), cmul(x[2], y[1])),
                  csub(cmul(x[2], y[0]), cmul(x[0], y[2])),
                  csub(cmul(x[0], y[1]), cmul(x[1], y[0]))]
            raw = [cconj(c) for c in cr]
        else:
            raise Bad('expr rule')
        for t in range(3):
            req(ciszero(csub(raw[t], cscale_real(given[t], g))), f'expression for {v} mismatch')
        Vx[v] = given
    res = []
    for r in cert['residuals']:
        f = F[r['rel']]
        a, b, m = V_(r['a']), V_(r['b']), int(r['m'])
        req(f['type'] == 'REL' and frozenset([V_(f['a']), V_(f['b'])]) == frozenset([a, b])
            and int(f['m']) == m, 'residual relation')
        req(a in Vx and b in Vx, 'residual vertex undefined')
        Kb = mat_vec(K_power_coords(m - 1, mode), Vx[b])
        raw = CZ
        for t in range(3):
            raw = cadd(raw, cmul(cconj(Vx[a][t]), Kb[t]))
        poly = load_cpoly(r['poly'])
        g = pos_product(r.get('removed', []))
        req(ciszero(csub(raw, cscale_real(poly, g))), 'residual mismatch')
        res.append(poly)
    ps = cert['positivstellensatz']
    fix = phasefix if cert.get('phase_fix') else (lambda p: p)
    lhs = ZERO
    for mlt in ps['multipliers']:
        k = int(mlt['residual'])
        req(0 <= k < len(res), 'multiplier index')
        part = mlt['part']
        req(part in ('re', 'im'), 'part')
        comp = res[k][0] if part == 're' else res[k][1]
        lhs = lhs + load_rpoly(mlt['poly']) * comp
    rhs = ZERO
    strict = False
    for t in ps['terms']:
        c = Fraction(t['coef'])
        req(c >= 0, 'negative coefficient')
        tp = ONE
        for nm in t['atoms']:
            if nm in POS:
                tp = tp * POS[nm]
            elif nm in NONNEG:
                tp = tp * NONNEG[nm]
            else:
                raise Bad(f'unknown atom {nm}')
        if c > 0 and all(nm in POS for nm in t['atoms']):
            strict = True
        rhs = rhs + tp * QQ(c.numerator, c.denominator)
    req(strict, 'no strictly positive term')
    req(fix(lhs) - fix(rhs) == 0, 'Positivstellensatz identity fails')


def check(cert, saved_cores=None):
    if saved_cores is not None and 'source' in cert:
        tag, k = cert['source']['tag'], cert['source']['core_index']
        if tag in saved_cores:
            saved = saved_cores[tag][k]
            rl = cert.get('relabeling')
            if rl is not None:
                sig, pis = rl['settings'], rl['outcomes']
                req(sorted(sig) == list(range(int(cert['P']))), 'relabel settings')
                req(len(pis) == int(cert['P']) and all(sorted(p) == [0, 1, 2] for p in pis), 'relabel outcomes')
                saved = [[[sig[u[0]], pis[u[0]][u[1]]], [sig[w[0]], pis[w[0]][w[1]]]] for u, w in saved]
            want = {frozenset([V_(u), V_(w)]) for u, w in saved}
            have = {frozenset([V_(u), V_(w)]) for u, w in cert['edges']}
            req(want == have, 'edge set differs from saved core')
        else:
            raise Bad(f'no saved cores for tag {tag}')
    F = derive_facts(cert)
    if cert['method'] == 'combinatorial':
        check_combinatorial(cert, F)
    elif cert['method'] == 'algebraic':
        check_algebraic(cert, F)
    else:
        raise Bad('method')
    return True


def main(argv):
    import time
    cdir = argv[0]
    cores = {}
    files = []
    it = iter(argv[1:])
    for a in it:
        if a == '--cores':
            tag, path = next(it).split('=', 1)
            cores[tag] = json.load(open(path))['cores']
        elif a == '--only':
            files = next(it).split(',')
    if not files:
        files = sorted(f for f in os.listdir(cdir) if f.endswith('.json'))
    nok = 0
    out = []
    for fn in files:
        cert = json.load(open(os.path.join(cdir, fn)))
        t0 = time.time()
        try:
            check(cert, cores if cores else None)
            st = 'OK'
            nok += 1
        except Exception as ex:  # report everything
            st = f'FAIL {type(ex).__name__}: {ex}'
        rec = {'file': fn, 'method': cert.get('method'), 'mode': cert.get('mode'),
               'phase_fix': bool(cert.get('phase_fix')),
               'distinct_rays': bool(cert.get('assumptions', {}).get('distinct_rays')),
               'status': st, 'seconds': round(time.time() - t0, 2)}
        out.append(rec)
        print(json.dumps(rec), flush=True)
    print(json.dumps({'checked': len(files), 'ok': nok}), flush=True)


if __name__ == '__main__':
    main(sys.argv[1:])
