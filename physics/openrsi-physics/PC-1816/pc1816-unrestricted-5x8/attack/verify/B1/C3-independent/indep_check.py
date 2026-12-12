#!/usr/bin/env python3
"""Independent re-check of claim C3 (P5 core certificates), written from scratch.

Mathematical statement checked per certificate (derived independently):
  No Hermitian PD 3x3 K and nonzero s_{x,i} in C^3 with s_{x,i}^* K s_{x,j} = 0 (i != j)
  and u^* v = 0 for every core edge (u, v)  [optionally: all rays pairwise distinct].
Facts: REL(a,b,m): a^* K^m b = 0.   PROP(a,b,k): a = c K^k b, c != 0.
Coordinates (algebraic certificates): S = reference setting's vectors, N = S^-1 K S is Hermitian PD
and a^* K^m b = a_vec^* N^(m-1) b_vec.  Mode B: X = N, mode A: X = N^-1.

Own polynomial arithmetic: complex polynomial = pair (Re, Im) of real polynomials in the nine real
variables d0 d1 d2 a01 b01 a02 b02 a12 b12 (dict exponent-tuple -> int/Fraction).
"""
import glob
import json
import os
import sys
from fractions import Fraction

NV = 9
IDX = {n: i for i, n in enumerate(['d0', 'd1', 'd2', 'a01', 'b01', 'a02', 'b02', 'a12', 'b12'])}
ZERO_E = (0,) * NV


# ---------------- real polynomials
def r_add(p, q, s=1):
    out = dict(p)
    for e, c in q.items():
        v = out.get(e, 0) + s * c
        if v != 0:
            out[e] = v
        else:
            out.pop(e, None)
    return out


def r_mul(p, q):
    out = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            out[e] = out.get(e, 0) + c1 * c2
    return {e: c for e, c in out.items() if c != 0}


def r_var(name):
    e = [0] * NV
    e[IDX[name]] = 1
    return {tuple(e): 1}


def r_const(c):
    return {} if c == 0 else {ZERO_E: c}


def r_restrict(p):
    """evaluate at b01 = b12 = 0"""
    return {e: c for e, c in p.items() if e[IDX['b01']] == 0 and e[IDX['b12']] == 0}


# ---------------- complex polynomials (pairs)
CZ = ({}, {})


def c_add(p, q, s=1):
    return (r_add(p[0], q[0], s), r_add(p[1], q[1], s))


def c_mul(p, q):
    re = r_add(r_mul(p[0], q[0]), r_mul(p[1], q[1]), -1)
    im = r_add(r_mul(p[0], q[1]), r_mul(p[1], q[0]))
    return (re, im)


def c_conj(p):
    return (p[0], {e: -c for e, c in p[1].items()})


def c_eq(p, q):
    d = c_add(p, q, -1)
    return not d[0] and not d[1]


def c_real(p):
    return (p, {})


def c_load(lst):
    re, im = {}, {}
    for item in lst:
        e = tuple(int(x) for x in item[0])
        assert len(e) == NV
        a = Fraction(item[1])
        b = Fraction(item[2]) if len(item) > 2 else Fraction(0)
        if a != 0:
            re[e] = re.get(e, 0) + a
        if b != 0:
            im[e] = im.get(e, 0) + b
    re = {e: c for e, c in re.items() if c != 0}
    im = {e: c for e, c in im.items() if c != 0}
    return (re, im)


# ---------------- matrices
d0, d1, d2 = (c_real(r_var(n)) for n in ('d0', 'd1', 'd2'))
x01 = (r_var('a01'), r_var('b01'))
x02 = (r_var('a02'), r_var('b02'))
x12 = (r_var('a12'), r_var('b12'))
XM = [[d0, x01, x02], [c_conj(x01), d1, x12], [c_conj(x02), c_conj(x12), d2]]
ONE = c_real(r_const(1))


def m_mul(A, B):
    return [[c_add(c_add(c_mul(A[i][0], B[0][j]), c_mul(A[i][1], B[1][j])), c_mul(A[i][2], B[2][j]))
             for j in range(3)] for i in range(3)]


def mv(A, v):
    return [c_add(c_add(c_mul(A[i][0], v[0]), c_mul(A[i][1], v[1])), c_mul(A[i][2], v[2])) for i in range(3)]


def det2(A, r, s, c1, c2):
    return c_add(c_mul(A[r][c1], A[s][c2]), c_mul(A[r][c2], A[s][c1]), -1)


def adjugate(A):
    # adj[i][j] = (-1)^(i+j) * det(A with row j and column i deleted)
    out = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rows = [r for r in range(3) if r != j]
            cols = [c for c in range(3) if c != i]
            m = det2(A, rows[0], rows[1], cols[0], cols[1])
            out[i][j] = m if (i + j) % 2 == 0 else c_add(CZ, m, -1)
    return out


ADJ = adjugate(XM)
DET = c_add(c_add(c_mul(XM[0][0], ADJ[0][0]), c_mul(XM[0][1], ADJ[1][0])), c_mul(XM[0][2], ADJ[2][0]))
# self-test: X * adj(X) = det * I
_P = m_mul(XM, ADJ)
for i in range(3):
    for j in range(3):
        assert c_eq(_P[i][j], DET if i == j else CZ), 'adjugate self-test failed'
assert not DET[1], 'det must be real'
X2 = m_mul(XM, XM)
A2 = m_mul(ADJ, ADJ)

_powcache = {}


def mat_pow(base_name, n):
    key = (base_name, n)
    if key not in _powcache:
        base = XM if base_name == 'X' else ADJ
        M = base
        for _ in range(n - 1):
            M = m_mul(M, base)
        _powcache[key] = M
    return _powcache[key]


def coord_pow(n, mode):
    """matrix proportional (positive factor) to N^n, N = coordinate matrix of K.  None = identity."""
    e = n if mode == 'B' else -n          # N^n = X^e
    if e == 0:
        return None
    if e > 0:
        return mat_pow('X', e)
    return mat_pow('A', -e)               # X^e = adj(X)^|e| / det^|e|, det > 0


def apply(n, v, mode):
    M = coord_pow(n, mode)
    return list(v) if M is None else mv(M, v)


def cross(x, y):
    return [c_add(c_mul(x[1], y[2]), c_mul(x[2], y[1]), -1),
            c_add(c_mul(x[2], y[0]), c_mul(x[0], y[2]), -1),
            c_add(c_mul(x[0], y[1]), c_mul(x[1], y[0]), -1)]


def herm(x, y):
    s = CZ
    for k in range(3):
        s = c_add(s, c_mul(c_conj(x[k]), y[k]))
    return s


# positive atoms (strictly > 0 for every Hermitian PD X), with own definitions
STRICT = {
    'd0': XM[0][0], 'd1': XM[1][1], 'd2': XM[2][2],
    'm01': det2(XM, 0, 1, 0, 1), 'm02': det2(XM, 0, 2, 0, 2), 'm12': det2(XM, 1, 2, 1, 2),
    'det': DET,
    'q0': X2[0][0], 'q1': X2[1][1], 'q2': X2[2][2],
    'n01': det2(X2, 0, 1, 0, 1), 'n02': det2(X2, 0, 2, 0, 2), 'n12': det2(X2, 1, 2, 1, 2),
    'p0': A2[0][0], 'p1': A2[1][1], 'p2': A2[2][2],
}
for k_, v_ in STRICT.items():
    assert not v_[1], f'atom {k_} must be real'
SQ = {}
for k, nm in enumerate(['d0', 'd1', 'd2', 'a01', 'b01', 'a02', 'b02', 'a12', 'b12']):
    if k >= 3:
        SQ['sq%d' % k] = c_real(r_mul(r_var(nm), r_var(nm)))


class Bad(Exception):
    pass


def req(c, msg):
    if not c:
        raise Bad(msg)


def V(x):
    return (int(x[0]), int(x[1]))


# ---------------- fact checking (own rule semantics)
def check_facts(cert, edgeset):
    distinct = bool(cert['assumptions'].get('distinct_rays'))
    rel = set()     # (a, b, m) both orientations
    prop = set()    # (a, b, k) both orientations
    facts = {}
    used_distinct = False
    for f in cert['facts']:
        fid = f['id']
        req(fid not in facts, 'dup id')
        a, b = V(f['a']), V(f['b'])
        for w in (a, b):
            req(0 <= w[0] < cert['P'] and 0 <= w[1] < 3, 'vertex range')
        rule = f['rule']
        if f['type'] == 'REL':
            m = int(f['m'])
            if rule == 'setting':
                req(a[0] == b[0] and a[1] != b[1] and m == 1, f'{fid} setting')
            elif rule == 'edge':
                req(frozenset((a, b)) in edgeset and m == 0, f'{fid} edge')
            elif rule == 'transfer':
                # PROP(a,y,k) & REL(y,b,q) => REL(a,b,q-k)  (or with a,b swapped; REL symmetric)
                ok = False
                for (A, B) in ((a, b), (b, a)):
                    for (pa, py, k) in prop:
                        if pa == A and (py, B, m + k) in rel:
                            ok = True
                            break
                    if ok:
                        break
                req(ok, f'{fid} transfer not derivable')
            else:
                raise Bad('unknown REL rule ' + rule)
            facts[fid] = ('REL', a, b, m)
            rel.add((a, b, m))
            rel.add((b, a, m))
        elif f['type'] == 'PROP':
            k = int(f['k'])
            if rule == 'chain':
                ok = any((a, y, k1) in prop and (y, b, k - k1) in prop
                         for (x0, y, k1) in list(prop) if x0 == a)
                req(ok, f'{fid} chain not derivable')
            elif rule == 'eigen':
                req(a == b and k in (1, -1), f'{fid} eigen form')
                ok = any(x0 == a and y0 == a and kk != 0 for (x0, y0, kk) in prop)
                req(ok, f'{fid} eigen premise missing')
            elif rule == 'perp':
                bb, cc = V(f['pair'][0]), V(f['pair'][1])
                j = int(f['j'])
                req(bb != cc, f'{fid} perp pair equal')
                ind = f['indep']
                if ind['kind'] == 'rel':
                    indep_ok = any((bb, cc, r) in rel for r in range(-60, 61))
                elif ind['kind'] == 'distinct_rays':
                    indep_ok = distinct and j == 0
                    used_distinct = True
                else:
                    indep_ok = False
                req(indep_ok, f'{fid} perp independence not justified')
                # need REL(A,bb,mm), REL(A,cc,mm+j), REL(D,bb,p), REL(D,cc,p+j), conclusion A = c K^(p-mm) D
                ok = False
                for (A, D, kk) in ((a, b, k), (b, a, -k)):
                    for (x0, y0, mm) in rel:
                        if x0 == A and y0 == bb and (A, cc, mm + j) in rel:
                            p = mm + kk
                            if (D, bb, p) in rel and (D, cc, p + j) in rel:
                                ok = True
                                break
                    if ok:
                        break
                req(ok, f'{fid} perp not derivable')
            else:
                raise Bad('unknown PROP rule ' + rule)
            facts[fid] = ('PROP', a, b, k)
            prop.add((a, b, k))
            prop.add((b, a, -k))
        else:
            raise Bad('unknown fact type')
    return facts, rel, prop, used_distinct


def check_contradiction(cert, facts):
    c = cert['contradiction']
    distinct = bool(cert['assumptions'].get('distinct_rays'))
    if c['rule'] == 'positivity':
        p, r = facts[c['prop']], facts[c['rel']]
        req(p[0] == 'PROP' and r[0] == 'REL', 'contradiction types')
        req({p[1], p[2]} == {r[1], r[2]}, 'contradiction pair mismatch')
        return False
    if c['rule'] == 'self_orthogonal':
        r = facts[c['fact']]
        req(r[0] == 'REL' and r[1] == r[2], 'self orth')
        return False
    if c['rule'] == 'distinct_rays':
        p = facts[c['fact']]
        req(distinct and p[0] == 'PROP' and p[3] == 0 and p[1] != p[2], 'distinct contradiction')
        return True
    raise Bad('unknown contradiction')


def atoms_prod(names, strict_only):
    t = ONE
    allstrict = True
    for nm in names:
        if nm in STRICT:
            t = c_mul(t, STRICT[nm])
        elif nm in SQ and not strict_only:
            t = c_mul(t, SQ[nm])
            allstrict = False
        else:
            raise Bad('bad atom ' + str(nm))
    return t, allstrict


def check_algebraic(cert, facts):
    R = int(cert['reference'])
    mode = cert.get('mode', 'B')
    req(mode in ('A', 'B'), 'mode')
    req(0 <= R < cert['P'], 'ref')
    Vx = {}
    for s in cert['expressions']:
        v = V(s['v'])
        req(v not in Vx, 'expr twice')
        if s['rule'] == 'REF':
            req(v[0] == R, 'REF outside ref')
            Vx[v] = [ONE if k == v[1] else CZ for k in range(3)]
            continue
        given = [c_load(c) for c in s['expr']]
        g, _ = atoms_prod(s['removed'], strict_only=True)
        if s['rule'] == 'PROPX':
            p = facts[s['prop']]
            w, k = V(s['w']), int(s['k'])
            req(p[0] == 'PROP', 'PROPX type')
            req((p[1], p[2], p[3]) in ((v, w, k), (w, v, -k)), 'PROPX orientation')   # v = c K^k w
            req(w in Vx, 'PROPX src')
            raw = apply(k, Vx[w], mode)
        elif s['rule'] == 'CROSS':
            vecs = []
            req(len(s['rels']) == 2, 'CROSS arity')
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                r = facts[rid]
                w, m = V(w), int(m)
                req(r[0] == 'REL' and {r[1], r[2]} == {v, w} and r[3] == m and w != v, 'CROSS rel')
                req(w in Vx, 'CROSS src')
                vecs.append(apply(m - 1, Vx[w], mode))
            raw = [c_conj(t) for t in cross(vecs[0], vecs[1])]
        else:
            raise Bad('expr rule')
        for k in range(3):
            req(c_eq(raw[k], c_mul(g, given[k])), f'expression {v} mismatch')
        Vx[v] = given
    res = []
    for r in cert['residuals']:
        f = facts[r['rel']]
        a, b, m = V(r['a']), V(r['b']), int(r['m'])
        req(f[0] == 'REL' and {f[1], f[2]} == {a, b} and f[3] == m, 'residual rel')
        req(a in Vx and b in Vx, 'residual vertices')
        raw = herm(Vx[a], apply(m - 1, Vx[b], mode))
        g, _ = atoms_prod(r['removed'], strict_only=True)
        poly = c_load(r['poly'])
        req(c_eq(raw, c_mul(g, poly)), 'residual mismatch')
        res.append(poly)
    pf = bool(cert.get('phase_fix'))
    fix = r_restrict if pf else (lambda p: p)
    ps = cert['positivstellensatz']
    lhs = {}
    for mlt in ps['multipliers']:
        k = int(mlt['residual'])
        req(0 <= k < len(res), 'mult idx')
        req(mlt['part'] in ('re', 'im'), 'part')
        lam = {}
        for mono, coef in mlt['poly']:
            e = tuple(int(x) for x in mono)
            lam[e] = lam.get(e, 0) + Fraction(coef)
        lam = {e: c for e, c in lam.items() if c != 0}
        comp = res[k][0] if mlt['part'] == 're' else res[k][1]
        lhs = r_add(lhs, r_mul(lam, fix(comp)))
    rhs = {}
    strict = False
    for t in ps['terms']:
        c = Fraction(t['coef'])
        req(c >= 0, 'negative coef')
        tp, allstrict = atoms_prod(t['atoms'], strict_only=False)
        req(not tp[1], 'term not real')
        if c > 0 and allstrict:
            strict = True
        rhs = r_add(rhs, r_mul(r_const(c), fix(tp[0])))
    req(strict, 'no strict term')
    req(not r_add(fix(lhs), fix(rhs), -1), 'identity fails')
    return pf


def main():
    certdir, statefile, outfile = sys.argv[1], sys.argv[2], sys.argv[3]
    cores = json.load(open(statefile))['cores']
    rows = []
    for fn in sorted(glob.glob(os.path.join(certdir, 'P5_core*.json'))):
        idx = int(os.path.basename(fn)[len('P5_core'):-len('.json')])
        cert = json.load(open(fn))
        row = {'core': idx, 'file': os.path.basename(fn), 'method': cert.get('method')}
        try:
            req(cert.get('P') == 5, 'P != 5')
            src = cert.get('source', {})
            req(src.get('tag') == 'P5' and src.get('core_index') == idx, 'source mismatch')
            req(cert.get('relabeling') is None, 'relabeling present (not handled)')
            saved = {frozenset((V(u), V(v))) for u, v in cores[idx]}
            have = {frozenset((V(u), V(v))) for u, v in cert['edges']}
            req(len(cert['edges']) == len(have), 'duplicate edges in cert')
            req(saved == have, 'edges differ from saved core')
            req(all(len(e) == 2 for e in have) and all(len({w[0] for w in e}) == 2 for e in have),
                'edge within a setting')
            facts, rel, prop, used_d = check_facts(cert, have)
            if cert['method'] == 'combinatorial':
                used_d2 = check_contradiction(cert, facts)
                row['phase_fix'] = False
            elif cert['method'] == 'algebraic':
                used_d2 = False
                row['phase_fix'] = check_algebraic(cert, facts)
                row['mode'] = cert.get('mode')
            else:
                raise Bad('method')
            row['flag_distinct'] = bool(cert['assumptions'].get('distinct_rays'))
            row['uses_distinct'] = bool(used_d or used_d2)
            row['schmidt_rank'] = cert['assumptions'].get('schmidt_rank')
            row['ok'] = True
        except (Bad, KeyError, ValueError, TypeError, AssertionError) as ex:
            row['ok'] = False
            row['error'] = repr(ex)
        row['n_settings'] = len({w[0] for e in cores[idx] for w in e})
        rows.append(row)
        print(json.dumps(row), flush=True)
    json.dump(rows, open(outfile, 'w'), indent=1)


if __name__ == '__main__':
    main()
