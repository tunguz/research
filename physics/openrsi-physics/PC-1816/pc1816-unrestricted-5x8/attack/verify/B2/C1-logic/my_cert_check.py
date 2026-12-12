#!/usr/bin/env python3
"""Independent checker (verifier B2/C1-logic) for the combinatorial metric-power certificates.

Written from the mathematical rules only (not from B1/B2 checker code).  Semantics:
  K Hermitian positive definite 3x3 (Schmidt rank 3), every vertex (x,i) a NONZERO vector,
  setting facts  X_{x,i}^* K X_{x,j} = 0 (i != j),  edge facts u^* v = 0.
  REL(a,b,m):  a^* K^m b = 0      (symmetric in a,b)
  PROP(a,b,k): a = c K^k b, c != 0 (equivalently b = c^-1 K^-k a)
Rules re-derived here:
  transfer : PROP(a,b,k), REL(b,c,q)      -> REL(a,c,q-k)
  chain    : PROP(a,b,k), PROP(b,c,l)     -> PROP(a,c,k+l)
  eigen    : PROP(a,a,k), k != 0          -> PROP(a,a,1)
  perp     : REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), b != c, plus a fact REL(b,c,r)
             (=> b and K^j c independent)   -> PROP(a,d,p-m)   [K^m a, K^p d both span perp(b, K^j c)]
  contradictions: REL(a,a,m); PROP(a,b,k) together with REL(a,b,m).
NO distinct-ray rule is accepted.  Premises must occur earlier in the fact list.
Also checks the certificate's edge set equals the saved core (as an unordered edge set).
"""
import json
import os
import sys


def T(v):
    return (int(v[0]), int(v[1]))


def rel_key(a, b, m):
    return (min(a, b), max(a, b), m)


def prop_forms(a, b, k):
    return [(a, b, k), (b, a, -k)]


def check(cert, core_edges):
    assert cert['method'] == 'combinatorial', 'not combinatorial'
    assert cert['assumptions'].get('distinct_rays') is False, 'distinct_rays flag set'
    P = cert['P']
    cedges = {frozenset((T(u), T(v))) for u, v in cert['edges']}
    core = {frozenset((T(u), T(v))) for u, v in core_edges}
    assert cedges == core, 'certificate edges != saved core'
    for e in core:
        u, v = tuple(e)
        assert u[0] != v[0], 'edge inside a setting'
        assert 0 <= u[0] < P and 0 <= v[0] < P and 0 <= u[1] < 3 and 0 <= v[1] < 3
    facts = {}       # id -> ('REL', key) or ('PROP', (a,b,k))
    order = []
    for f in cert['facts']:
        fid = f['id']
        assert fid not in facts, 'duplicate id'
        prem = f['premises']
        for p in prem:
            assert p in facts, f'premise {p} of fact {fid} not earlier'
        a, b = T(f['a']), T(f['b'])
        rule = f['rule']
        if f['type'] == 'REL':
            m = int(f['m'])
            if rule == 'setting':
                assert not prem and a[0] == b[0] and a[1] != b[1] and m == 1, f'bad setting fact {fid}'
            elif rule == 'edge':
                assert not prem and m == 0 and frozenset((a, b)) in core, f'bad edge fact {fid}'
            elif rule == 'transfer':
                assert len(prem) == 2
                kp, pp = facts[prem[0]]
                kr, rr = facts[prem[1]]
                assert kp == 'PROP' and kr == 'REL', 'transfer premise types'
                ok = False
                for (pa, pb, k) in prop_forms(*pp):
                    # REL(pb, c, q) with c either end of rr
                    x, y, q = rr
                    for (s, c) in ((x, y), (y, x)):
                        if s == pb and pa == a and c == b and m == q - k:
                            ok = True
                        if s == pb and pa == b and c == a and m == q - k:
                            ok = True
                assert ok, f'transfer fact {fid} does not follow'
            else:
                raise AssertionError(f'unknown REL rule {rule}')
            facts[fid] = ('REL', rel_key(a, b, m))
        elif f['type'] == 'PROP':
            k = int(f['k'])
            assert not (a == b and k == 0), 'trivial PROP'
            if rule == 'chain':
                assert len(prem) == 2
                k1, p1 = facts[prem[0]]
                k2, p2 = facts[prem[1]]
                assert k1 == 'PROP' and k2 == 'PROP'
                ok = False
                for (x1, y1, l1) in prop_forms(*p1):
                    for (x2, y2, l2) in prop_forms(*p2):
                        if y1 == x2:
                            for (aa, bb, kk) in prop_forms(x1, y2, l1 + l2):
                                if (aa, bb, kk) == (a, b, k):
                                    ok = True
                assert ok, f'chain fact {fid} does not follow'
            elif rule == 'eigen':
                assert len(prem) == 1
                k1, p1 = facts[prem[0]]
                assert k1 == 'PROP'
                x1, y1, l1 = p1
                assert x1 == y1 and l1 != 0 and a == b == x1 and abs(k) == 1, f'bad eigen {fid}'
            elif rule == 'perp':
                assert len(prem) == 4
                b0, c0 = T(f['pair'][0]), T(f['pair'][1])
                j = int(f['j'])
                assert b0 != c0
                ks = [facts[p] for p in prem]
                assert all(kk == 'REL' for kk, _ in ks)
                r1, r2, r3, r4 = [v for _, v in ks]

                def has(rk, s, t, pw):
                    return rk == rel_key(s, t, pw)
                # find a, m, d, p consistent with the four premises
                ok = False
                cand_a = {r1[0], r1[1]}
                cand_d = {r3[0], r3[1]}
                for A in cand_a:
                    m1 = r1[2]
                    if not (has(r1, A, b0, m1) and has(r2, A, c0, m1 + j)):
                        continue
                    for D in cand_d:
                        p1 = r3[2]
                        if not (has(r3, D, b0, p1) and has(r4, D, c0, p1 + j)):
                            continue
                        if A == D and m1 == p1:
                            continue
                        for (aa, bb, kk) in prop_forms(A, D, p1 - m1):
                            if (aa, bb, kk) == (a, b, k):
                                ok = True
                assert ok, f'perp fact {fid} does not follow'
                ind = f['indep']
                assert ind['kind'] == 'rel', f'perp {fid} independence kind {ind["kind"]} not allowed'
                assert ind['fact'] in facts, 'indep fact not earlier'
                ki, ri = facts[ind['fact']]
                assert ki == 'REL' and {ri[0], ri[1]} == {b0, c0}, f'perp {fid} independence fact wrong'
            else:
                raise AssertionError(f'unknown PROP rule {rule}')
            facts[fid] = ('PROP', (a, b, k))
        else:
            raise AssertionError('unknown fact type')
        order.append(fid)
    con = cert['contradiction']
    if con['rule'] == 'self_orthogonal':
        kk, v = facts[con['fact']]
        assert kk == 'REL' and v[0] == v[1], 'self_orthogonal contradiction wrong'
    elif con['rule'] == 'positivity':
        kp, pv = facts[con['prop']]
        kr, rv = facts[con['rel']]
        assert kp == 'PROP' and kr == 'REL'
        a, b, k = pv
        assert {a, b} == {rv[0], rv[1]}, 'positivity contradiction wrong'
    else:
        raise AssertionError(f'contradiction rule {con["rule"]} not allowed')
    return len(cert['facts']), con['rule']


def main():
    state = json.load(open(sys.argv[1]))
    cdir = sys.argv[2]
    res = []
    for k, info in enumerate(state['core_info']):
        cert = json.load(open(os.path.join(cdir, info['cert_file'])))
        n, rule = check(cert, state['cores'][k])
        res.append((k, n, rule))
    print(json.dumps({'checked': len(res), 'all_ok': True, 'details': res}))


if __name__ == '__main__':
    main()
