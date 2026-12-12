#!/usr/bin/env python3
"""Independent exact checker for the core-unrealizability certificates (standard library only).

Statement certified for a core (an edge list on Alice outcomes (x, i)):
  There is no Hermitian positive-definite 3x3 matrix K (Schmidt rank 3, K = G^{-1})
  together with nonzero vectors X_{x,i} in C^3 such that
    (S) X_{x,i}^* K X_{x,j} = 0 for i != j            (each setting is a K-orthogonal basis),
    (E) u^* v = 0 for every edge (u, v) of the core.
  If a certificate is flagged assumptions.distinct_rays, the statement is restricted to
  configurations in which all vertices span pairwise distinct rays.

Rules checked (all exact):
  REL(a,b,m) means a^* K^m b = 0 (symmetric in a, b);  PROP(a,b,k) means a = c K^k b, c != 0
  (equivalently b = c' K^-k a).
  setting / edge       base facts (S) with m = 1 and (E) with m = 0.
  transfer             PROP(a,b,k), REL(b,c,q)  =>  REL(a,c,q-k).
  chain                PROP(a,b,k), PROP(b,c,l) =>  PROP(a,c,k+l).
  eigen                PROP(a,a,k), k != 0      =>  PROP(a,a,1)   (K^k and K share eigenvectors).
  perp                 REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j) and b, K^j c independent
                       => PROP(a,d,p-m)   (K^m a and K^p d both span the perpendicular of b, K^j c).
                       Independence: some REL(b,c,r) holds (then b = lam K^j c would give
                       lam^* c^* K^(j+r) c = 0), or j = 0, b != c under the distinct-ray assumption.
  contradictions       PROP(a,b,k) & REL(a,b,m)  =>  b^* K^(m+k) b = 0;  REL(a,a,m);  distinct rays.
Algebraic certificates: coordinates in the K-orthonormal basis of a reference setting R.  In
these coordinates K acts as a Hermitian PD matrix; the certificate works with a variable Hermitian
matrix X = [[d0, a01+i b01, a02+i b02], [conj, d1, a12+i b12], [conj, conj, d2]] (nine real
variables) which is either that matrix (mode 'B') or its inverse (mode 'A'); in both cases X is PD.
Relations read a^* K^m b = a_vec^* N^(m-1) b_vec with N = X (mode B) or N = X^-1 (mode A).
M_n denotes the coordinate matrix of K^n up to a positive factor: mode B: X^n (n >= 0),
adj(X)^(-n) (n < 0); mode A: the same with n replaced by -n.  Each vertex expression V(v) equals
lambda_v * v_vec for a scalar lambda_v (possibly 0); the checker verifies how each one is built:
  REF    V((R,i)) = e_i;
  PROPX  M_k V(w) = g V(v) for PROP(v,w,k);
  CROSS  conj(M_{m1-1}V(w1) x M_{m2-1}V(w2)) = g V(v) for REL(v,w1,m1), REL(v,w2,m2)
         (v_vec is orthogonal to both vectors, so the conjugated cross product is a multiple of it);
with g a product of positive atoms.  Residuals: V(a)^* M_{m-1} V(b) = g r for REL(a,b,m), so r = 0.
Positive atoms (each > 0 for every PD X): d_i = X_ii; m_ij = principal 2x2 minors of X; det X;
q_i = (X^2)_ii; n_ij = principal 2x2 minors of X^2; p_i = (adj(X)^2)_ii.  Nonnegative atoms:
sq_k = (k-th real coordinate)^2 for the six off-diagonal coordinates.
Phase normalisation (certificates flagged phase_fix): conjugating X by a diagonal unitary D and
replacing every coordinate vector v_vec by D v_vec maps realizations to realizations (the reference
basis vectors only acquire phases), so WLOG X_01 and X_12 are real, i.e. b01 = b12 = 0.  For such
certificates the identity below is checked after setting b01 = b12 = 0 in the residuals and terms.
Positivstellensatz: sum_k (alpha_k Re r_k + beta_k Im r_k) = sum_j c_j t_j with real rational
polynomials alpha, beta, rational c_j >= 0, t_j products of atoms, and some c_j > 0 on a product
of positive atoms only.  At a realization the left side is 0 while the right side is > 0.

Relabelling: a certificate may carry 'relabeling' (a permutation of settings and, per setting, of
outcomes).  Renaming settings/outcomes maps realizations to realizations, so a certificate for the
relabelled edge set proves the saved core unrealizable; with --cores the checker verifies that the
relabelling maps the saved core exactly onto the certified edge set.

usage: python3 check_certificates.py [CERT_DIR_OR_FILES ...] [--cores TAG=STATE_JSON ...]
"""
import json
import os
import sys
from fractions import Fraction
from itertools import combinations

NV = 9  # d0 d1 d2 a01 b01 a02 b02 a12 b12


# ------------------------------------------------------------------ polynomials over Q(i)
def P_const(re, im=0):
    c = (Fraction(re), Fraction(im))
    return {} if c == (0, 0) else {(0,) * NV: c}


def P_var(k):
    m = [0] * NV
    m[k] = 1
    return {tuple(m): (Fraction(1), Fraction(0))}


def P_add(p, q, sign=1):
    r = dict(p)
    for m, (a, b) in q.items():
        c, d = r.get(m, (Fraction(0), Fraction(0)))
        c, d = c + sign * a, d + sign * b
        if c == 0 and d == 0:
            r.pop(m, None)
        else:
            r[m] = (c, d)
    return r


def P_mul(p, q):
    r = {}
    for m1, (a, b) in p.items():
        for m2, (c, d) in q.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            e, f = r.get(m, (Fraction(0), Fraction(0)))
            r[m] = (e + a * c - b * d, f + a * d + b * c)
    return {m: v for m, v in r.items() if v != (0, 0)}


def P_conj(p):
    return {m: (a, -b) for m, (a, b) in p.items()}


def P_re(p):
    return {m: (a, Fraction(0)) for m, (a, b) in p.items() if a != 0}


def P_im(p):
    return {m: (b, Fraction(0)) for m, (a, b) in p.items() if b != 0}


def P_phasefix(p):
    """Restrict to b01 = b12 = 0 (variables 4 and 8)."""
    return {m: v for m, v in p.items() if m[4] == 0 and m[8] == 0}


def P_eq(p, q):
    return not P_add(p, q, -1)


def P_load(lst):
    out = {}
    for item in lst:
        if len(item) == 3:
            m, a, b = item
        else:
            m, a = item
            b = '0'
        # Exponent vectors must be genuine monomials: NV nonnegative integers.  Without this check
        # a Laurent multiplier such as d0 * a01^-1 would be accepted (found by the B1/C5 audit).
        need(isinstance(m, (list, tuple)) and len(m) == NV
             and all(type(e) is int and e >= 0 for e in m), f'bad exponent vector {m!r}')
        a, b = Fraction(a), Fraction(b)
        if a != 0 or b != 0:
            out[tuple(m)] = (a, b)
    return out


I_UNIT = P_const(0, 1)
X = [P_var(k) for k in range(NV)]
D0, D1, D2, A01, B01, A02, B02, A12, B12 = X
E01 = P_add(A01, P_mul(I_UNIT, B01))
E02 = P_add(A02, P_mul(I_UNIT, B02))
E12 = P_add(A12, P_mul(I_UNIT, B12))
MB = [[D0, E01, E02], [P_conj(E01), D1, E12], [P_conj(E02), P_conj(E12), D2]]


def M_mul(Xm, Ym):
    return [[P_add(P_add(P_mul(Xm[r][0], Ym[0][c]), P_mul(Xm[r][1], Ym[1][c])), P_mul(Xm[r][2], Ym[2][c]))
             for c in range(3)] for r in range(3)]


def M_vec(Xm, v):
    return [P_add(P_add(P_mul(Xm[r][0], v[0]), P_mul(Xm[r][1], v[1])), P_mul(Xm[r][2], v[2])) for r in range(3)]


def minor(Xm, r1, r2, c1, c2):
    return P_add(P_mul(Xm[r1][c1], Xm[r2][c2]), P_mul(Xm[r1][c2], Xm[r2][c1]), -1)


def M_adj(Xm):
    cof = [[None] * 3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            rr = [i for i in range(3) if i != r]
            cc = [i for i in range(3) if i != c]
            m = minor(Xm, rr[0], rr[1], cc[0], cc[1])
            cof[r][c] = m if (r + c) % 2 == 0 else P_add({}, m, -1)
    return [[cof[c][r] for c in range(3)] for r in range(3)]


ADJ = M_adj(MB)
DET = P_add(P_add(P_mul(MB[0][0], ADJ[0][0]), P_mul(MB[0][1], ADJ[1][0])), P_mul(MB[0][2], ADJ[2][0]))
MB2 = M_mul(MB, MB)
ADJ2 = M_mul(ADJ, ADJ)
STRICT = {'d0': D0, 'd1': D1, 'd2': D2,
          'm01': minor(MB, 0, 1, 0, 1), 'm02': minor(MB, 0, 2, 0, 2), 'm12': minor(MB, 1, 2, 1, 2),
          'det': DET,
          'q0': MB2[0][0], 'q1': MB2[1][1], 'q2': MB2[2][2],
          'n01': minor(MB2, 0, 1, 0, 1), 'n02': minor(MB2, 0, 2, 0, 2), 'n12': minor(MB2, 1, 2, 1, 2),
          'p0': ADJ2[0][0], 'p1': ADJ2[1][1], 'p2': ADJ2[2][2]}
_POW = {}


def M_power(n):
    """X^n for n >= 0, adj(X)^(-n) for n < 0 (None = identity)."""
    if n == 0:
        return None
    if n not in _POW:
        base = MB if n > 0 else ADJ
        Mx = base
        for _ in range(abs(n) - 1):
            Mx = M_mul(Mx, base)
        _POW[n] = Mx
    return _POW[n]


def apply_power(n, v, mode='B'):
    """Coordinates of K^n v (up to a positive factor): mode B: K acts as X; mode A: K acts as X^-1."""
    if mode == 'A':
        n = -n
    elif mode != 'B':
        raise Fail('unknown mode')
    Mx = M_power(n)
    return v if Mx is None else M_vec(Mx, v)


def cross(x, y):
    return [P_add(P_mul(x[1], y[2]), P_mul(x[2], y[1]), -1),
            P_add(P_mul(x[2], y[0]), P_mul(x[0], y[2]), -1),
            P_add(P_mul(x[0], y[1]), P_mul(x[1], y[0]), -1)]


def herm(x, y):
    s = {}
    for k in range(3):
        s = P_add(s, P_mul(P_conj(x[k]), y[k]))
    return s


def atom_poly(name):
    if name in STRICT:
        return STRICT[name]
    if name.startswith('sq'):
        k = int(name[2:])
        if not 3 <= k < NV:
            raise ValueError('bad square atom')
        return P_mul(X[k], X[k])
    raise ValueError(f'unknown atom {name}')


def atoms_product(names):
    p = P_const(1)
    for nm in names:
        if nm not in STRICT:
            raise ValueError(f'{nm} is not a positive atom')
        p = P_mul(p, STRICT[nm])
    return p


# ------------------------------------------------------------------ certificate checking
class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def vt(x):
    return (int(x[0]), int(x[1]))


def check_facts(cert):
    P = cert['P']
    edges = {frozenset((vt(u), vt(v))) for u, v in cert['edges']}
    for u, v in cert['edges']:
        need(vt(u)[0] != vt(v)[0], 'edge inside one setting')
        need(0 <= vt(u)[0] < P and 0 <= vt(v)[0] < P and 0 <= vt(u)[1] < 3 and 0 <= vt(v)[1] < 3, 'bad vertex')
    distinct = bool(cert['assumptions'].get('distinct_rays'))
    facts = {}
    for f in cert['facts']:
        fid = f['id']
        need(fid not in facts, 'duplicate fact id')
        a, b = vt(f['a']), vt(f['b'])
        need(all(0 <= w[0] < P and 0 <= w[1] < 3 for w in (a, b)), f'fact {fid}: vertex out of range')
        for prem in f['premises']:
            need(prem in facts, f'fact {fid}: premise {prem} not yet established')
        rule = f['rule']
        if f['type'] == 'REL':
            m = f['m']
            if rule == 'setting':
                need(a[0] == b[0] and a != b and m == 1, f'fact {fid}: bad setting fact')
            elif rule == 'edge':
                need(frozenset((a, b)) in edges and m == 0, f'fact {fid}: not an edge')
            elif rule == 'transfer':
                p, r = (facts[i] for i in f['premises'])
                need(p['type'] == 'PROP' and r['type'] == 'REL', f'fact {fid}: transfer premises')
                ok = False
                for (pa, pb, k) in orient_prop(p):
                    if pa != a:
                        continue
                    for (ra, rb, q) in orient_rel(r):
                        if ra == pb and rb == b and m == q - k:
                            ok = True
                need(ok, f'fact {fid}: transfer does not match')
            else:
                raise Fail(f'fact {fid}: unknown REL rule {rule}')
        elif f['type'] == 'PROP':
            k = f['k']
            if rule == 'chain':
                p1, p2 = (facts[i] for i in f['premises'])
                need(p1['type'] == 'PROP' and p2['type'] == 'PROP', f'fact {fid}: chain premises')
                ok = any(x1 == a and y1 == x2 and y2 == b and k == k1 + k2
                         for (x1, y1, k1) in orient_prop(p1) for (x2, y2, k2) in orient_prop(p2))
                need(ok, f'fact {fid}: chain does not match')
            elif rule == 'eigen':
                (p1,) = (facts[i] for i in f['premises'])
                need(p1['type'] == 'PROP' and vt(p1['a']) == vt(p1['b']) == a == b and p1['k'] != 0 and k == 1,
                     f'fact {fid}: eigen does not match')
            elif rule == 'perp':
                r1, r2, r3, r4 = (facts[i] for i in f['premises'])
                need(all(r['type'] == 'REL' for r in (r1, r2, r3, r4)), f'fact {fid}: perp premises')
                bb, cc = vt(f['pair'][0]), vt(f['pair'][1])
                j = f['j']
                m = rel_power(r1, a, bb)
                n = rel_power(r2, a, cc)
                p = rel_power(r3, b, bb)
                q = rel_power(r4, b, cc)
                need(None not in (m, n, p, q), f'fact {fid}: perp premises do not involve the stated vertices')
                need(n - m == j and q - p == j and k == p - m, f'fact {fid}: perp exponents')
                need(not (a == b and m == p), f'fact {fid}: trivial perp')
                ind = f['indep']
                if ind['kind'] == 'rel':
                    need(ind['fact'] in facts, f'fact {fid}: independence fact missing')
                    r = facts[ind['fact']]
                    need(r['type'] == 'REL' and {vt(r['a']), vt(r['b'])} == {bb, cc} and bb != cc,
                         f'fact {fid}: independence fact does not match')
                elif ind['kind'] == 'distinct_rays':
                    need(distinct and j == 0 and bb != cc, f'fact {fid}: distinct-ray independence not allowed')
                else:
                    raise Fail(f'fact {fid}: unknown independence')
            else:
                raise Fail(f'fact {fid}: unknown PROP rule {rule}')
        else:
            raise Fail('unknown fact type')
        facts[fid] = f
    return facts


def orient_prop(f):
    a, b, k = vt(f['a']), vt(f['b']), f['k']
    return [(a, b, k), (b, a, -k)]


def orient_rel(f):
    a, b, m = vt(f['a']), vt(f['b']), f['m']
    return [(a, b, m), (b, a, m)]


def rel_power(f, x, y):
    a, b = vt(f['a']), vt(f['b'])
    if (a, b) == (x, y) or (a, b) == (y, x):
        return f['m']
    return None


def check_combinatorial(cert, facts):
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = facts[c['prop']], facts[c['rel']]
        need(p['type'] == 'PROP' and r['type'] == 'REL', 'contradiction types')
        need({vt(p['a']), vt(p['b'])} == {vt(r['a']), vt(r['b'])}, 'contradiction: different pairs')
    elif c['rule'] == 'self_orthogonal':
        r = facts[c['fact']]
        need(r['type'] == 'REL' and vt(r['a']) == vt(r['b']), 'self-orthogonality')
    elif c['rule'] == 'distinct_rays':
        p = facts[c['fact']]
        need(cert['assumptions'].get('distinct_rays') and p['type'] == 'PROP' and p['k'] == 0
             and vt(p['a']) != vt(p['b']), 'distinct-ray contradiction')
    else:
        raise Fail('unknown contradiction')


def check_algebraic(cert, facts):
    R = cert['reference']
    mode = cert.get('mode', 'B')
    need(0 <= R < cert['P'], 'bad reference')
    V = {}
    for s in cert['expressions']:
        v = vt(s['v'])
        need(0 <= v[0] < cert['P'] and 0 <= v[1] < 3, 'expression vertex out of range')
        need(v not in V, f'expression for {v} given twice')
        if s['rule'] == 'REF':
            need(v[0] == R, 'REF outside the reference setting')
            V[v] = [P_const(1) if k == v[1] else {} for k in range(3)]
            continue
        given = [P_load(c) for c in s['expr']]
        g = atoms_product(s['removed'])
        if s['rule'] == 'PROPX':
            p = facts[s['prop']]
            need(p['type'] == 'PROP', 'PROPX needs a PROP fact')
            w, k = vt(s['w']), s['k']
            need((v, w, k) in orient_prop(p), 'PROPX orientation')
            need(w in V, 'PROPX source undefined')
            raw = apply_power(k, V[w], mode)
        elif s['rule'] == 'CROSS':
            vecs = []
            for rid, w, m in zip(s['rels'], s['w'], s['m']):
                r = facts[rid]
                w = vt(w)
                need(r['type'] == 'REL' and (v, w, m) in orient_rel(r), 'CROSS relation mismatch')
                need(w in V and w != v, 'CROSS source undefined')
                vecs.append(apply_power(m - 1, V[w], mode))
            raw = [P_conj(c) for c in cross(vecs[0], vecs[1])]
        else:
            raise Fail('unknown expression rule')
        for k in range(3):
            need(P_eq(raw[k], P_mul(g, given[k])), f'expression for {v} does not match its construction')
        need(any(given), f'expression for {v} is identically zero')
        V[v] = given
    res = []
    for r in cert['residuals']:
        f = facts[r['rel']]
        a, b, m = vt(r['a']), vt(r['b']), r['m']
        need(f['type'] == 'REL' and (a, b, m) in orient_rel(f), 'residual relation mismatch')
        need(a in V and b in V, 'residual uses undefined vertex')
        raw = herm(V[a], apply_power(m - 1, V[b], mode))
        poly = P_load(r['poly'])
        need(P_eq(raw, P_mul(atoms_product(r['removed']), poly)), 'residual polynomial mismatch')
        res.append(poly)
    ps = cert['positivstellensatz']
    fix = P_phasefix if cert.get('phase_fix') else (lambda p: p)
    lhs = {}
    for mlt in ps['multipliers']:
        k = mlt['residual']
        need(0 <= k < len(res), 'multiplier index')
        lam = P_load([[mu, c, '0'] for mu, c in mlt['poly']])
        comp = fix(P_re(res[k]) if mlt['part'] == 're' else P_im(res[k]))
        need(mlt['part'] in ('re', 'im'), 'multiplier part')
        lhs = P_add(lhs, P_mul(lam, comp))
    rhs = {}
    strict_pos = False
    for t in ps['terms']:
        c = Fraction(t['coef'])
        need(c >= 0, 'negative coefficient on a nonnegative term')
        tp = P_const(1)
        for nm in t['atoms']:
            tp = P_mul(tp, atom_poly(nm))
        if c > 0 and all(nm in STRICT for nm in t['atoms']):
            strict_pos = True
        rhs = P_add(rhs, P_mul(P_const(c), fix(tp)))
    need(strict_pos, 'no strictly positive term')
    need(P_eq(fix(lhs), fix(rhs)), 'Positivstellensatz identity fails')


def check_certificate(cert, cores=None):
    if cores is not None and 'source' in cert:
        src = cert['source']
        tag, k = src['tag'], src['core_index']
        if tag in cores:
            saved = cores[tag][k]
            rl = cert.get('relabeling')
            if rl is not None:
                sig, pis = rl['settings'], rl['outcomes']
                need(sorted(sig) == list(range(len(sig))) and len(sig) == cert['P'], 'relabeling: not a permutation')
                need(all(sorted(p) == [0, 1, 2] for p in pis) and len(pis) == cert['P'], 'relabeling: bad outcomes')
                saved = [[[sig[u[0]], pis[u[0]][u[1]]], [sig[v[0]], pis[v[0]][v[1]]]] for u, v in saved]
            want = {frozenset((vt(u), vt(v))) for u, v in saved}
            have = {frozenset((vt(u), vt(v))) for u, v in cert['edges']}
            need(want == have, f'edges differ from saved core {tag}[{k}]')
    facts = check_facts(cert)
    if cert['method'] == 'combinatorial':
        check_combinatorial(cert, facts)
    elif cert['method'] == 'algebraic':
        check_algebraic(cert, facts)
    else:
        raise Fail('unknown method')
    return True


def main(argv):
    paths, cores = [], {}
    it = iter(argv)
    for a in it:
        if a == '--cores':
            tag, path = next(it).split('=', 1)
            with open(path) as f:
                cores[tag] = json.load(f)['cores']
        else:
            paths.append(a)
    if not paths:
        paths = [os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificates')]
    files = []
    for p in paths:
        if os.path.isdir(p):
            files += sorted(os.path.join(p, f) for f in os.listdir(p) if f.endswith('.json'))
        else:
            files.append(p)
    ok = bad = 0
    summary = {}
    for fn in files:
        with open(fn) as f:
            cert = json.load(f)
        try:
            check_certificate(cert, cores or None)
            ok += 1
            status = 'OK'
        except (Fail, KeyError, ValueError, TypeError) as ex:
            bad += 1
            status = f'FAIL: {ex}'
        src = cert.get('source', {})
        key = src.get('tag', '?')
        summary.setdefault(key, []).append(src.get('core_index'))
        flag = ' [distinct rays assumed]' if cert['assumptions'].get('distinct_rays') else ''
        print(f'{os.path.basename(fn)}: {cert["method"]}{flag}: {status}', flush=True)
    print(json.dumps({'checked': ok + bad, 'ok': ok, 'failed': bad,
                      'cores_by_tag': {k: sorted(v) for k, v in summary.items()}}))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
