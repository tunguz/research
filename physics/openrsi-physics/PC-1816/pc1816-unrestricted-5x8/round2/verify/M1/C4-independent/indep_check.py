#!/usr/bin/env python3
"""Independent exact re-check of B1-format core certificates (claim C4, track M1).

Written from the mathematical statement only (it does not import or copy check_certificates.py).
Polynomial arithmetic: sympy sparse polynomial ring over QQ in the nine real coordinates
d0 d1 d2 a01 b01 a02 b02 a12 b12; a complex polynomial is a pair (re, im) of real polynomials.

Statement for an edge set E on vertices (x, i), x < P, i < 3:
  no Hermitian positive-definite K and nonzero vectors v_(x,i) in C^3 with
  v_(x,i)^* K v_(x,j) = 0 (i != j)  and  u^* w = 0 for every edge {u, w}.
Coordinates: T = K-orthonormalised vectors of the reference setting R (T^* K T = I).  Then
  u^* K^m w = u_c^* N^(m-1) w_c,  N = T^* K^2 T  (Hermitian PD),  and  v = c K^k w  <=>  v_c = c N^k w_c.
The certificate's variable matrix X is N (mode 'B') or N^-1 (mode 'A').  Coordinate matrix of K^n
up to a positive scalar: mode B: X^n (n>=0), adj(X)^|n| (n<0); mode A: exponent negated.
"""
import json
import os
import sys
import time
from fractions import Fraction

from sympy.polys.rings import ring
from sympy.polys.domains import QQ

NAMES = "d0 d1 d2 a01 b01 a02 b02 a12 b12"
RG, D0, D1, D2, A01, B01, A02, B02, A12, B12 = ring(NAMES, QQ)
GENS = [D0, D1, D2, A01, B01, A02, B02, A12, B12]
NV = 9
ZERO = RG(0)
ONE = RG(1)


class Bad(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise Bad(msg)


class CP:
    """complex polynomial re + i im (re, im real polynomials in the 9 real coordinates)"""
    __slots__ = ('re', 'im')

    def __init__(self, re, im=None):
        self.re = re
        self.im = ZERO if im is None else im

    def __add__(self, o):
        return CP(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return CP(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return CP(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return CP(self.re, -self.im)

    def rmul(self, p):  # multiply by a real polynomial
        return CP(self.re * p, self.im * p)

    def zero(self):
        return (not self.re) and (not self.im)


CZ = CP(ZERO)
C1 = CP(ONE)

XM = [[CP(D0), CP(A01, B01), CP(A02, B02)],
      [CP(A01, -B01), CP(D1), CP(A12, B12)],
      [CP(A02, -B02), CP(A12, -B12), CP(D2)]]


def mmul(A, B):
    return [[A[r][0] * B[0][c] + A[r][1] * B[1][c] + A[r][2] * B[2][c] for c in range(3)] for r in range(3)]


def mvec(A, v):
    return [A[r][0] * v[0] + A[r][1] * v[1] + A[r][2] * v[2] for r in range(3)]


def adjugate(A):
    # adj(A)[r][c] = (-1)^(r+c) * minor(A without row c, column r)
    out = [[None] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rows = [i for i in range(3) if i != c]
            cols = [j for j in range(3) if j != r]
            mnr = A[rows[0]][cols[0]] * A[rows[1]][cols[1]] - A[rows[0]][cols[1]] * A[rows[1]][cols[0]]
            out[r][c] = mnr if (r + c) % 2 == 0 else CZ - mnr
    return out


def det3(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))


def pminor(A, i, j):
    return A[i][i] * A[j][j] - A[i][j] * A[j][i]


ADJ = adjugate(XM)
# sanity: X * adj(X) = det(X) I
DETC = det3(XM)
_chk = mmul(XM, ADJ)
for _r in range(3):
    for _c in range(3):
        _t = _chk[_r][_c] - (DETC if _r == _c else CZ)
        assert _t.zero(), 'adjugate wrong'
X2 = mmul(XM, XM)
ADJ2 = mmul(ADJ, ADJ)


def realpart_checked(z, name):
    assert not z.im, f'atom {name} not real'
    return z.re


# strictly positive on every Hermitian PD X:
POS = {}
for i in range(3):
    POS[f'd{i}'] = realpart_checked(XM[i][i], f'd{i}')            # diagonal entries of PD
    POS[f'q{i}'] = realpart_checked(X2[i][i], f'q{i}')            # diagonal of X^2 (PD)
    POS[f'p{i}'] = realpart_checked(ADJ2[i][i], f'p{i}')          # diagonal of adj(X)^2 (PD)
for (i, j) in ((0, 1), (0, 2), (1, 2)):
    POS[f'm{i}{j}'] = realpart_checked(pminor(XM, i, j), f'm{i}{j}')   # principal minors of X
    POS[f'n{i}{j}'] = realpart_checked(pminor(X2, i, j), f'n{i}{j}')   # principal minors of X^2
POS['det'] = realpart_checked(DETC, 'det')
# nonnegative: squares of the six off-diagonal real coordinates
NONNEG = {f'sq{k}': GENS[k] * GENS[k] for k in range(3, 9)}

_POWCACHE = {}


def kpow_matrix(n, mode):
    """coordinate matrix of K^n up to a positive scalar factor; None = identity"""
    req(mode in ('A', 'B'), f'unknown mode {mode}')
    e = n if mode == 'B' else -n
    if e == 0:
        return None
    key = e
    if key not in _POWCACHE:
        base = XM if e > 0 else ADJ
        M = base
        for _ in range(abs(e) - 1):
            M = mmul(M, base)
        _POWCACHE[key] = M
    return _POWCACHE[key]


def apply_kpow(n, v, mode):
    M = kpow_matrix(n, mode)
    return list(v) if M is None else mvec(M, v)


def to_q(s):
    f = Fraction(s)
    return QQ(f.numerator, f.denominator)


def load_real(lst):
    d = {}
    for item in lst:
        req(isinstance(item, list) and len(item) == 2, 'bad real term')
        mon, c = item
        req(isinstance(mon, list) and len(mon) == NV and all(type(e) is int and e >= 0 for e in mon),
            f'bad monomial {mon!r}')
        req(tuple(mon) not in d, 'repeated monomial')
        q = to_q(c)
        if q != 0:
            d[tuple(mon)] = q
    return RG.from_dict(d) if d else ZERO


def load_complex(lst):
    dr, di = {}, {}
    seen = set()
    for item in lst:
        req(isinstance(item, list) and len(item) in (2, 3), 'bad complex term')
        mon = item[0]
        req(isinstance(mon, list) and len(mon) == NV and all(type(e) is int and e >= 0 for e in mon),
            f'bad monomial {mon!r}')
        req(tuple(mon) not in seen, 'repeated monomial')
        seen.add(tuple(mon))
        re = to_q(item[1])
        im = to_q(item[2]) if len(item) == 3 else QQ(0)
        if re != 0:
            dr[tuple(mon)] = re
        if im != 0:
            di[tuple(mon)] = im
    return CP(RG.from_dict(dr) if dr else ZERO, RG.from_dict(di) if di else ZERO)


def phase_restrict(p):
    """evaluate at b01 = b12 = 0 (generator indices 4 and 8)"""
    d = {m: c for m, c in p.items() if m[4] == 0 and m[8] == 0}
    return RG.from_dict(d) if d else ZERO


def vtx(x):
    req(isinstance(x, list) and len(x) == 2 and all(type(t) is int for t in x), f'bad vertex {x!r}')
    return (x[0], x[1])


# ------------------------------------------------------------------ facts
def check_facts(cert):
    P = cert['P']
    req(type(P) is int and 1 <= P <= 10, 'bad P')

    def inrange(v):
        return 0 <= v[0] < P and 0 <= v[1] < 3

    E = set()
    for e in cert['edges']:
        u, w = vtx(e[0]), vtx(e[1])
        req(inrange(u) and inrange(w), 'edge vertex out of range')
        req(u[0] != w[0], 'edge inside a setting')
        E.add(frozenset((u, w)))
    req(not cert['assumptions'].get('distinct_rays'), 'certificate assumes distinct rays')
    F = {}
    used_rules = {}
    for f in cert['facts']:
        fid = f['id']
        req(fid not in F, f'duplicate fact id {fid}')
        a, b = vtx(f['a']), vtx(f['b'])
        req(inrange(a) and inrange(b), f'fact {fid} vertex out of range')
        prem = f['premises']
        req(all(p in F for p in prem), f'fact {fid}: premise not established earlier')
        rule = f['rule']
        used_rules[rule] = used_rules.get(rule, 0) + 1
        PF = [F[p] for p in prem]
        if f['type'] == 'REL':
            m = f['m']
            req(type(m) is int, 'REL power not int')
            if rule == 'setting':
                req(not prem and a[0] == b[0] and a[1] != b[1] and m == 1, f'fact {fid}: bad setting fact')
            elif rule == 'edge':
                req(not prem and frozenset((a, b)) in E and m == 0, f'fact {fid}: bad edge fact')
            elif rule == 'transfer':
                # x = c K^k y (c != 0) and y^* K^q z = 0  =>  x^* K^(q-k) z = 0
                req(len(PF) == 2, f'fact {fid}: transfer needs 2 premises')
                props = [g for g in PF if g['type'] == 'PROP']
                rels = [g for g in PF if g['type'] == 'REL']
                req(len(props) == 1 and len(rels) == 1, f'fact {fid}: transfer premise types')
                p, r = props[0], rels[0]
                ok = False
                for (x, y, k) in ((vtx(p['a']), vtx(p['b']), p['k']), (vtx(p['b']), vtx(p['a']), -p['k'])):
                    for (y2, z, q) in ((vtx(r['a']), vtx(r['b']), r['m']), (vtx(r['b']), vtx(r['a']), r['m'])):
                        if y2 != y:
                            continue
                        # derived REL(x, z, q-k), symmetric
                        if {x, z} == {a, b} and (x, z) in ((a, b), (b, a)) and m == q - k:
                            ok = True
                req(ok, f'fact {fid}: transfer mismatch')
            else:
                raise Bad(f'fact {fid}: unknown REL rule {rule}')
        elif f['type'] == 'PROP':
            k = f['k']
            req(type(k) is int, 'PROP power not int')
            if rule == 'chain':
                # x = c K^k1 y, y = c' K^k2 z  =>  x = cc' K^(k1+k2) z
                req(len(PF) == 2 and all(g['type'] == 'PROP' for g in PF), f'fact {fid}: chain premises')
                ok = False
                for g1, g2 in ((PF[0], PF[1]), (PF[1], PF[0])):
                    for (x, y, k1) in ((vtx(g1['a']), vtx(g1['b']), g1['k']), (vtx(g1['b']), vtx(g1['a']), -g1['k'])):
                        for (y2, z, k2) in ((vtx(g2['a']), vtx(g2['b']), g2['k']),
                                            (vtx(g2['b']), vtx(g2['a']), -g2['k'])):
                            if y2 != y:
                                continue
                            if (x, z, k1 + k2) == (a, b, k) or (z, x, -(k1 + k2)) == (a, b, k):
                                ok = True
                req(ok, f'fact {fid}: chain mismatch')
            elif rule == 'eigen':
                # x = c K^j x with j != 0  =>  x is a K-eigenvector (K PD Hermitian, t -> t^j injective on t>0)
                req(len(PF) == 1 and PF[0]['type'] == 'PROP', f'fact {fid}: eigen premise')
                g = PF[0]
                req(vtx(g['a']) == vtx(g['b']) == a == b and g['k'] != 0 and k in (1, -1),
                    f'fact {fid}: eigen mismatch')
            elif rule == 'perp':
                # REL(a,bb,m), REL(a,cc,m+j), REL(d,bb,p), REL(d,cc,p+j), {bb, K^j cc} independent
                # => K^m a and K^p d both span the orthogonal complement of span{bb, K^j cc}
                # => a = c K^(p-m) d
                req(len(PF) == 4 and all(g['type'] == 'REL' for g in PF), f'fact {fid}: perp premises')
                bb, cc = vtx(f['pair'][0]), vtx(f['pair'][1])
                req(inrange(bb) and inrange(cc) and bb != cc, f'fact {fid}: bad pair')
                j = f['j']
                d = b

                def pw(g, x, y):
                    s = (vtx(g['a']), vtx(g['b']))
                    return g['m'] if s in ((x, y), (y, x)) else None

                m_ = pw(PF[0], a, bb)
                n_ = pw(PF[1], a, cc)
                p_ = pw(PF[2], d, bb)
                q_ = pw(PF[3], d, cc)
                req(None not in (m_, n_, p_, q_), f'fact {fid}: perp premise vertices')
                req(n_ == m_ + j and q_ == p_ + j and k == p_ - m_, f'fact {fid}: perp exponents')
                ind = f['indep']
                req(ind.get('kind') == 'rel', f'fact {fid}: independence kind {ind.get("kind")} not accepted')
                req(ind['fact'] in F, f'fact {fid}: independence fact missing')
                g = F[ind['fact']]
                # bb^* K^r cc = 0 with bb = lam K^j cc gives conj(lam) cc^* K^(j+r) cc = 0, so lam = 0: impossible
                req(g['type'] == 'REL' and {vtx(g['a']), vtx(g['b'])} == {bb, cc},
                    f'fact {fid}: independence fact mismatch')
            else:
                raise Bad(f'fact {fid}: unknown PROP rule {rule}')
        else:
            raise Bad(f'fact {fid}: unknown type')
        F[fid] = f
    return F, used_rules


def orients_prop(f):
    return [(vtx(f['a']), vtx(f['b']), f['k']), (vtx(f['b']), vtx(f['a']), -f['k'])]


def orients_rel(f):
    return [(vtx(f['a']), vtx(f['b']), f['m']), (vtx(f['b']), vtx(f['a']), f['m'])]


def atom_product(names, strict_only):
    p = ONE
    for nm in names:
        if nm in POS:
            p = p * POS[nm]
        elif (not strict_only) and nm in NONNEG:
            p = p * NONNEG[nm]
        else:
            raise Bad(f'atom {nm} not allowed here')
    return p


def check_algebraic(cert, F):
    mode = cert.get('mode', 'B')
    req(mode in ('A', 'B'), 'mode')
    R = cert['reference']
    req(type(R) is int and 0 <= R < cert['P'], 'reference')
    V = {}
    for s in cert['expressions']:
        v = vtx(s['v'])
        req(0 <= v[0] < cert['P'] and 0 <= v[1] < 3 and v not in V, f'expression vertex {v}')
        if s['rule'] == 'REF':
            req(v[0] == R, 'REF outside reference setting')
            V[v] = [C1 if t == v[1] else CZ for t in range(3)]
            continue
        given = [load_complex(c) for c in s['expr']]
        req(len(given) == 3, 'expression length')
        g = atom_product(s['removed'], strict_only=True)
        if s['rule'] == 'PROPX':
            f = F[s['prop']]
            req(f['type'] == 'PROP', 'PROPX on non-PROP fact')
            w = vtx(s['w'])
            req((v, w, s['k']) in orients_prop(f), 'PROPX orientation')
            req(w in V, 'PROPX source not yet defined')
            raw = apply_kpow(s['k'], V[w], mode)
        elif s['rule'] == 'CROSS':
            req(len(s['rels']) == 2 and len(s['w']) == 2 and len(s['m']) == 2, 'CROSS arity')
            ys = []
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                f = F[rid]
                w = vtx(w)
                req(f['type'] == 'REL' and (v, w, m) in orients_rel(f), 'CROSS relation mismatch')
                req(w in V and w != v, 'CROSS source undefined')
                ys.append(apply_kpow(m - 1, V[w], mode))
            y1, y2 = ys
            cr = [y1[1] * y2[2] - y1[2] * y2[1], y1[2] * y2[0] - y1[0] * y2[2], y1[0] * y2[1] - y1[1] * y2[0]]
            raw = [c.conj() for c in cr]
        else:
            raise Bad(f'unknown expression rule {s["rule"]}')
        for t in range(3):
            req((raw[t] - given[t].rmul(g)).zero(), f'expression for {v} wrong (component {t})')
        req(not all(c.zero() for c in given), f'expression for {v} identically zero')
        V[v] = given
    res = []
    for r in cert['residuals']:
        f = F[r['rel']]
        a, b, m = vtx(r['a']), vtx(r['b']), r['m']
        req(f['type'] == 'REL' and (a, b, m) in orients_rel(f), 'residual relation mismatch')
        req(a in V and b in V, 'residual vertex undefined')
        y = apply_kpow(m - 1, V[b], mode)
        raw = V[a][0].conj() * y[0] + V[a][1].conj() * y[1] + V[a][2].conj() * y[2]
        poly = load_complex(r['poly'])
        g = atom_product(r['removed'], strict_only=True)
        req((raw - poly.rmul(g)).zero(), 'residual polynomial wrong')
        res.append(poly)
    ps = cert['positivstellensatz']
    pf = bool(cert.get('phase_fix'))
    fix = phase_restrict if pf else (lambda p: p)
    lhs = ZERO
    for mlt in ps['multipliers']:
        k = mlt['residual']
        req(type(k) is int and 0 <= k < len(res), 'multiplier index')
        req(mlt['part'] in ('re', 'im'), 'multiplier part')
        lam = load_real(mlt['poly'])
        comp = res[k].re if mlt['part'] == 're' else res[k].im
        lhs = lhs + fix(lam) * fix(comp)
    rhs = ZERO
    strict = False
    for t in ps['terms']:
        c = to_q(t['coef'])
        req(c >= 0, 'negative coefficient')
        tp = atom_product(t['atoms'], strict_only=False)
        if c > 0 and all(nm in POS for nm in t['atoms']):
            strict = True
        rhs = rhs + fix(tp) * c
    req(strict, 'no strictly positive term')
    diff = fix(lhs) - fix(rhs)
    req(not diff, 'Positivstellensatz identity fails')
    req(bool(rhs), 'rhs zero')
    degs = {sum(m) for m in rhs.keys()}
    return {'mode': mode, 'phase_fix': pf, 'reference': R, 'n_residuals': len(res),
            'n_multipliers': len(ps['multipliers']), 'n_terms': len(ps['terms']),
            'rhs_total_degree': max(degs), 'rhs_homogeneous': len(degs) == 1,
            'recorded_degree': ps.get('degree'), 'rhs_monomials': len(rhs)}


def edge_set(lst):
    return {frozenset((vtx(u), vtx(w))) for u, w in lst}


def check_one(cert, cores):
    info = {}
    src = cert.get('source', {})
    info['source'] = src
    info['method'] = cert['method']
    req(cert['method'] == 'algebraic', 'not algebraic')
    info['assumptions'] = cert['assumptions']
    E = edge_set(cert['edges'])
    info['n_edges'] = len(E)
    info['settings_used'] = sorted({v[0] for e in E for v in e})
    # match against saved core
    if cores is not None:
        tag, k = src['tag'], src['core_index']
        req(tag in cores, f'no cores for tag {tag}')
        saved = cores[tag][k]
        rl = cert.get('relabeling')
        if rl is not None:
            sig, pis = rl['settings'], rl['outcomes']
            req(sorted(sig) == list(range(cert['P'])), 'relabeling settings not a permutation')
            req(len(pis) == cert['P'] and all(sorted(p) == [0, 1, 2] for p in pis), 'relabeling outcomes')
            saved = [[[sig[u[0]], pis[u[0]][u[1]]], [sig[w[0]], pis[w[0]][w[1]]]] for u, w in saved]
        info['relabeled'] = rl is not None
        req(edge_set(saved) == E, f'edge set differs from saved core {tag}[{k}]')
        info['matches_saved_core'] = True
    F, rules = check_facts(cert)
    info['rules'] = rules
    info.update(check_algebraic(cert, F))
    return info


def main(argv):
    paths, cores = [], {}
    out = None
    it = iter(argv)
    for a in it:
        if a == '--cores':
            tag, p = next(it).split('=', 1)
            with open(p) as fh:
                cores[tag] = json.load(fh)['cores']
        elif a == '--out':
            out = next(it)
        else:
            paths.append(a)
    files = []
    for p in paths:
        if os.path.isdir(p):
            files += sorted(os.path.join(p, f) for f in os.listdir(p) if f.endswith('.json'))
        else:
            files.append(p)
    results = []
    nok = 0
    for fn in files:
        t0 = time.time()
        with open(fn) as fh:
            cert = json.load(fh)
        try:
            info = check_one(cert, cores or None)
            status = 'OK'
            nok += 1
        except (Bad, KeyError, ValueError, TypeError, IndexError) as ex:
            info = {'error': f'{type(ex).__name__}: {ex}'}
            status = 'FAIL'
        info['file'] = os.path.basename(fn)
        info['status'] = status
        info['seconds'] = round(time.time() - t0, 2)
        results.append(info)
        print(f"{info['file']}: {status} {info.get('error', '')} deg={info.get('rhs_total_degree')} "
              f"rec={info.get('recorded_degree')} mode={info.get('mode')} pf={info.get('phase_fix')} "
              f"t={info['seconds']}s", flush=True)
    summ = {'checked': len(results), 'ok': nok, 'failed': len(results) - nok}
    print(json.dumps(summ))
    if out:
        with open(out, 'w') as fh:
            json.dump({'summary': summ, 'results': results}, fh, indent=1, default=str)
    return 0 if nok == len(results) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
