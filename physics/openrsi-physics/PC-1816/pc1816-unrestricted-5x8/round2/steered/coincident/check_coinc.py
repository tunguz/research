#!/usr/bin/env python3
"""Standalone exact checker for combinatorial certificates of the coincident-ray model (track M2).
Standard library only; written independently of the generating code (exact_engine / cclosure).

Statement certified.  For the core (edges E, coincidences C, non-coincidences N; vertex pairs of
Alice outcomes (x, i), (y, j) with x != y) there is NO Hermitian positive-definite 3x3 matrix K and
nonzero vectors X_{x,i} in C^3 with
   (S) X_{x,i}^* K X_{x,j} = 0 (i != j)       (E) u^* v = 0 for (u, v) in E
   (C) u = lambda v (lambda != 0) for (u,v) in C      (N) u, v linearly independent for (u,v) in N.
No distinct-ray assumption is allowed (a certificate flagged distinct_rays is rejected).

Facts: REL(a,b,m): a^* K^m b = 0;  PROP(a,b,k): a = c K^k b with c != 0.  Rules:
  setting   REL(x_i, x_j, 1)                 edge   REL(u, v, 0), (u,v) in E
  coinc     PROP(u, v, 0), (u,v) in C        transfer PROP(a,b,k), REL(b,c,q) => REL(a,c,q-k)
  chain     PROP(a,b,k), PROP(b,c,l) => PROP(a,c,k+l)
  eigen     PROP(a,a,k), k != 0 => PROP(a,a,1)    (K PD: K^k and K have the same eigenvectors)
  perp      REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), b and K^j c independent
            => PROP(a,d,p-m).  Independence: REL(b,c,r) for some r (b = lam K^j c would give
            c^* K^(j+r) c = 0), or j = 0 and (b,c) in N.
  contradictions: PROP(a,b,k) & REL(a,b,m) (b^* K^(m+k) b = 0);  REL(a,a,m);  PROP(a,b,0) with (a,b) in N.
With --cores STATE.json the certificate's (E, C, N) must equal the saved core (up to the stored
relabelling, if any).
usage: check_coinc.py CERT_DIR_OR_FILES... [--cores STATE.json]
"""
import json
import os
import sys


class Bad(Exception):
    pass


def need(c, msg):
    if not c:
        raise Bad(msg)


def V(x):
    need(isinstance(x, (list, tuple)) and len(x) == 2 and all(type(t) is int for t in x), f'bad vertex {x!r}')
    return (x[0], x[1])


def P2(p):
    a, b = V(p[0]), V(p[1])
    return frozenset((a, b))


def check(cert, saved=None):
    need(cert.get('method') in ('combinatorial', 'algebraic'), 'unknown method')
    need(not cert.get('assumptions', {}).get('distinct_rays'), 'distinct-ray assumption not allowed')
    if cert['method'] == 'algebraic':
        need(not cert.get('noncoincidences'), 'algebraic certificates cannot use non-coincidences')
    P = cert['P']
    need(type(P) is int and P >= 1, 'bad P')

    def inrange(v):
        return 0 <= v[0] < P and 0 <= v[1] < 3

    Es, Cs, Ns = set(), set(), set()
    for key, S in (('edges', Es), ('coincidences', Cs), ('noncoincidences', Ns)):
        for p in cert.get(key, []):
            a, b = V(p[0]), V(p[1])
            need(inrange(a) and inrange(b) and a[0] != b[0], f'{key}: pair {p} not across settings')
            S.add(frozenset((a, b)))
    need(not (Cs & Ns), 'a pair is both coincident and non-coincident')
    if saved is not None:
        need(Es == {P2(p) for p in saved['E']} and Cs == {P2(p) for p in saved['C']}
             and Ns == {P2(p) for p in saved['N']}, 'premises differ from the saved core')
    REL, PROP = {}, {}          # canonical keys -> True
    facts = {}

    def relkey(a, b, m):
        return (min(a, b), max(a, b), m)

    def propkey(a, b, k):
        return (a, b, k) if a <= b else (b, a, -k)

    def has_rel(a, b, m):
        return relkey(a, b, m) in REL

    def has_prop(a, b, k):
        return propkey(a, b, k) in PROP

    for f in cert['facts']:
        fid = f['id']
        need(type(fid) is int and fid not in facts, 'bad/duplicate fact id')
        for q in f['premises']:
            need(q in facts, f'fact {fid}: premise {q} not established before')
        a, b = V(f['a']), V(f['b'])
        need(inrange(a) and inrange(b), f'fact {fid}: vertex out of range')
        rule, typ = f['rule'], f['type']
        prem = [facts[q] for q in f['premises']]
        if typ == 'REL':
            m = f['m']
            need(type(m) is int, 'bad exponent')
            if rule == 'setting':
                need(a[0] == b[0] and a != b and m == 1 and not prem, f'fact {fid}: bad setting fact')
            elif rule == 'edge':
                need(frozenset((a, b)) in Es and m == 0 and not prem, f'fact {fid}: not a listed edge')
            elif rule == 'transfer':
                need(len(prem) == 2 and prem[0]['type'] == 'PROP' and prem[1]['type'] == 'REL', f'fact {fid}: premises')
                p, r = prem
                ok = False
                for (pa, pb, k) in ((V(p['a']), V(p['b']), p['k']), (V(p['b']), V(p['a']), -p['k'])):
                    for (ra, rb) in ((V(r['a']), V(r['b'])), (V(r['b']), V(r['a']))):
                        if pa == a and ra == pb and rb == b and m == r['m'] - k:
                            ok = True
                need(ok, f'fact {fid}: transfer mismatch')
            else:
                raise Bad(f'fact {fid}: unknown REL rule {rule}')
            REL[relkey(a, b, m)] = True
        elif typ == 'PROP':
            k = f['k']
            need(type(k) is int, 'bad exponent')
            need(not (a == b and k == 0), f'fact {fid}: trivial PROP')
            if rule == 'coinc':
                need(frozenset((a, b)) in Cs and k == 0 and not prem, f'fact {fid}: not a listed coincidence')
            elif rule == 'chain':
                need(len(prem) == 2 and all(q['type'] == 'PROP' for q in prem), f'fact {fid}: premises')
                p1, p2 = prem
                ok = False
                for (x1, y1, k1) in ((V(p1['a']), V(p1['b']), p1['k']), (V(p1['b']), V(p1['a']), -p1['k'])):
                    for (x2, y2, k2) in ((V(p2['a']), V(p2['b']), p2['k']), (V(p2['b']), V(p2['a']), -p2['k'])):
                        if x1 == a and y1 == x2 and y2 == b and k == k1 + k2:
                            ok = True
                need(ok, f'fact {fid}: chain mismatch')
            elif rule == 'eigen':
                need(len(prem) == 1 and prem[0]['type'] == 'PROP', f'fact {fid}: premises')
                p1 = prem[0]
                need(V(p1['a']) == V(p1['b']) == a == b and p1['k'] != 0 and k == 1, f'fact {fid}: eigen mismatch')
            elif rule == 'perp':
                need(len(prem) == 4 and all(q['type'] == 'REL' for q in prem), f'fact {fid}: premises')
                bb, cc = V(f['pair'][0]), V(f['pair'][1])
                j = f['j']
                need(type(j) is int, 'bad j')

                def pw(r, x, y):
                    ra, rb = V(r['a']), V(r['b'])
                    if {ra, rb} == {x, y} and (ra, rb) in ((x, y), (y, x)):
                        return r['m']
                    return None
                mm, nn, pp, qq = pw(prem[0], a, bb), pw(prem[1], a, cc), pw(prem[2], b, bb), pw(prem[3], b, cc)
                need(None not in (mm, nn, pp, qq), f'fact {fid}: perp premises do not match the vertices')
                need(nn - mm == j and qq - pp == j and k == pp - mm, f'fact {fid}: perp exponents')
                need(not (a == b and mm == pp), f'fact {fid}: trivial perp')
                ind = f['indep']
                if ind['kind'] == 'rel':
                    need(ind['fact'] in facts, f'fact {fid}: independence fact not established')
                    r = facts[ind['fact']]
                    need(r['type'] == 'REL' and {V(r['a']), V(r['b'])} == {bb, cc} and bb != cc,
                         f'fact {fid}: independence fact mismatch')
                elif ind['kind'] == 'noncoinc':
                    need(j == 0 and bb != cc and frozenset((bb, cc)) in Ns, f'fact {fid}: noncoinc independence invalid')
                else:
                    raise Bad(f'fact {fid}: independence kind {ind["kind"]} not allowed')
            else:
                raise Bad(f'fact {fid}: unknown PROP rule {rule}')
            PROP[propkey(a, b, k)] = True
        else:
            raise Bad('unknown fact type')
        facts[fid] = f
    if cert['method'] == 'algebraic':
        # Positivstellensatz part: delegated to track B1's standalone checker (standard library only),
        # fed with the facts validated above (coincidence facts are PROP(u, v, 0)).
        here = os.path.dirname(os.path.abspath(__file__))
        certify = os.path.abspath(os.path.join(here, '..', '..', '..', 'attack', 'exact', 'certify'))
        if certify not in sys.path:
            sys.path.insert(0, certify)
        import check_certificates as B1
        try:
            B1.check_algebraic(cert, facts)
        except B1.Fail as ex:
            raise Bad(f'algebraic part: {ex}')
        return True
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = facts[c['prop']], facts[c['rel']]
        need(p['type'] == 'PROP' and r['type'] == 'REL', 'contradiction types')
        need({V(p['a']), V(p['b'])} == {V(r['a']), V(r['b'])}, 'contradiction pair mismatch')
    elif c['rule'] == 'self_orthogonal':
        r = facts[c['fact']]
        need(r['type'] == 'REL' and V(r['a']) == V(r['b']), 'self-orthogonality mismatch')
    elif c['rule'] == 'noncoinc':
        p = facts[c['fact']]
        need(p['type'] == 'PROP' and p['k'] == 0 and V(p['a']) != V(p['b'])
             and frozenset((V(p['a']), V(p['b']))) in Ns, 'noncoinc contradiction mismatch')
    else:
        raise Bad('unknown contradiction rule')
    return True


def main(argv):
    paths, saved = [], None
    it = iter(argv)
    for a in it:
        if a == '--cores':
            saved = json.load(open(next(it)))['cores']
        else:
            paths.append(a)
    files = []
    for p in paths:
        if os.path.isdir(p):
            files += sorted(os.path.join(p, f) for f in os.listdir(p) if f.endswith('.json'))
        else:
            files.append(p)
    ok = bad = 0
    for fn in files:
        cert = json.load(open(fn))
        sv = None
        if saved is not None and 'source' in cert:
            sv = saved[cert['source']['core_index']]
        try:
            check(cert, sv)
            ok += 1
            st = 'OK'
        except (Bad, KeyError, TypeError, ValueError, IndexError) as ex:
            bad += 1
            st = f'FAIL: {ex}'
        print(f'{os.path.basename(fn)}: {st}')
    print(json.dumps({'checked': ok + bad, 'ok': ok, 'failed': bad}))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
