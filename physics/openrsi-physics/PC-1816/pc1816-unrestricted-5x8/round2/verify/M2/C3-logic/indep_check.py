#!/usr/bin/env python3
"""Independent re-implementation (verifier C3-logic) of a checker for track M2's combinatorial
coincident-ray certificates.  Written from the mathematical statement only, not from check_coinc.py.

Semantics.  K Hermitian positive definite 3x3, nonzero X_v in C^3 for v = (setting, outcome).
  REL(a,b,m)  :  X_a^* K^m X_b = 0                    (symmetric in a, b)
  PROP(a,b,k) :  X_a = lam K^k X_b, lam != 0           (PROP(a,b,k) <=> PROP(b,a,-k))
Hypotheses: setting  REL(x_i,x_j,1) (i != j);  edge REL(u,v,0) (u,v) in E;  coinc PROP(u,v,0) (u,v) in C;
            N: (u,v) in N  =>  X_u, X_v linearly independent.
Derivations accepted (each re-derived here by hand):
  transfer: PROP(a,b,k), REL(b,c,q) => REL(a,c,q-k)
  chain:    PROP(a,b,k), PROP(b,c,l) => PROP(a,c,k+l)
  eigen:    PROP(a,a,k), k != 0       => PROP(a,a,1)
  perp:     REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), {b, K^j c} independent => PROP(a,d,p-m)
            independence: some REL(b,c,r) already derived (b != c), or j == 0 and (b,c) in N.
Contradictions: PROP(a,b,k) & REL(a,b,m);  REL(a,a,m);  PROP(a,b,0) & (a,b) in N.
The derived-fact store is keyed by canonical CONTENT; premises are looked up by id but then matched
by content against the store, so a premise must be a fact that was actually derived earlier.
usage: indep_check.py CERT_DIR [--json OUT]
"""
import json
import os
import sys


def vert(x, P):
    if not (isinstance(x, list) and len(x) == 2 and all(type(t) is int for t in x)):
        raise ValueError(f'bad vertex {x!r}')
    v = (x[0], x[1])
    if not (0 <= v[0] < P and 0 <= v[1] < 3):
        raise ValueError(f'vertex out of range {v}')
    return v


def pair(p, P):
    a, b = vert(p[0], P), vert(p[1], P)
    if a[0] == b[0]:
        raise ValueError(f'pair inside one setting {p}')
    return frozenset((a, b))


def rk(a, b, m):
    return ('R', min(a, b), max(a, b), m)


def pk(a, b, k):
    return ('P', a, b, k) if a <= b else ('P', b, a, -k)


def rel_of(f, P):
    if f['type'] != 'REL':
        raise ValueError('expected REL')
    return vert(f['a'], P), vert(f['b'], P), f['m']


def prop_of(f, P):
    if f['type'] != 'PROP':
        raise ValueError('expected PROP')
    return vert(f['a'], P), vert(f['b'], P), f['k']


def verify(cert):
    if cert.get('method') != 'combinatorial':
        raise ValueError('only combinatorial certificates handled here')
    if cert.get('assumptions', {}).get('distinct_rays'):
        raise ValueError('distinct-ray assumption')
    P = cert['P']
    E = {pair(p, P) for p in cert.get('edges', [])}
    C = {pair(p, P) for p in cert.get('coincidences', [])}
    N = {pair(p, P) for p in cert.get('noncoincidences', [])}
    if C & N:
        raise ValueError('C and N overlap')
    store = set()
    byid = {}
    for f in cert['facts']:
        fid = f['id']
        if fid in byid:
            raise ValueError('duplicate id')
        prem = []
        for q in f['premises']:
            if q not in byid:
                raise ValueError(f'premise {q} not yet derived')
            prem.append(byid[q])
        # each premise must be in the content store (it is, by construction of byid)
        rule = f['rule']
        if f['type'] == 'REL':
            a, b, m = rel_of(f, P)
            if type(m) is not int:
                raise ValueError('m not int')
            if rule == 'setting':
                ok = (not prem) and a[0] == b[0] and a[1] != b[1] and m == 1
            elif rule == 'edge':
                ok = (not prem) and m == 0 and a[0] != b[0] and frozenset((a, b)) in E
            elif rule == 'transfer':
                ok = False
                if len(prem) == 2:
                    pa, pb, k = prop_of(prem[0], P)
                    ra, rb, q = rel_of(prem[1], P)
                    # orientations of the PROP: (x = lam K^kk y)
                    for (x, y, kk) in ((pa, pb, k), (pb, pa, -k)):
                        for (s, t) in ((ra, rb), (rb, ra)):
                            # need x == a, y == s, t == b and m == q - kk
                            if x == a and y == s and t == b and m == q - kk:
                                ok = True
                            # also allow output orientation swapped (REL symmetric)
                            if x == b and y == s and t == a and m == q - kk:
                                ok = True
            else:
                raise ValueError(f'unknown REL rule {rule}')
            if not ok:
                raise ValueError(f'fact {fid} ({rule}) not justified')
            key = rk(a, b, m)
        elif f['type'] == 'PROP':
            a, b, k = prop_of(f, P)
            if type(k) is not int:
                raise ValueError('k not int')
            if a == b and k == 0:
                raise ValueError('trivial PROP')
            if rule == 'coinc':
                ok = (not prem) and k == 0 and a[0] != b[0] and frozenset((a, b)) in C
            elif rule == 'chain':
                ok = False
                if len(prem) == 2:
                    x1, y1, k1 = prop_of(prem[0], P)
                    x2, y2, k2 = prop_of(prem[1], P)
                    for (s1, t1, l1) in ((x1, y1, k1), (y1, x1, -k1)):
                        for (s2, t2, l2) in ((x2, y2, k2), (y2, x2, -k2)):
                            if t1 == s2:
                                # s1 = K^l1 t1 = K^(l1+l2) t2
                                if (s1, t2, l1 + l2) == (a, b, k) or (t2, s1, -(l1 + l2)) == (a, b, k):
                                    ok = True
            elif rule == 'eigen':
                ok = False
                if len(prem) == 1:
                    x, y, kk = prop_of(prem[0], P)
                    ok = (x == y == a == b) and kk != 0 and k == 1
            elif rule == 'perp':
                ok = False
                if len(prem) == 4 and all(q['type'] == 'REL' for q in prem):
                    bb, cc = vert(f['pair'][0], P), vert(f['pair'][1], P)
                    j = f['j']
                    rels = [rel_of(q, P) for q in prem]

                    def exp_between(r, x, y):
                        ra, rb, m = r
                        if (ra, rb) == (x, y) or (ra, rb) == (y, x):
                            return m
                        return None
                    # the four premises in the documented order: (a,bb), (a,cc), (d,bb), (d,cc)
                    m1 = exp_between(rels[0], a, bb)
                    m2 = exp_between(rels[1], a, cc)
                    m3 = exp_between(rels[2], b, bb)
                    m4 = exp_between(rels[3], b, cc)
                    if None not in (m1, m2, m3, m4) and type(j) is int and bb != cc:
                        # X_a^* K^m1 bb = 0 and X_a^* K^(m1+j) cc = 0 : K^m1 X_a  perp  bb, K^j cc
                        # X_d^* K^m3 bb = 0 and X_d^* K^(m3+j) cc = 0 : K^m3 X_d  perp  bb, K^j cc
                        if m2 == m1 + j and m4 == m3 + j and k == m3 - m1:
                            ind = f['indep']
                            if ind['kind'] == 'rel':
                                r = byid.get(ind['fact'])
                                if r is not None and r['type'] == 'REL':
                                    ra, rb, _ = rel_of(r, P)
                                    if {ra, rb} == {bb, cc} and rk(ra, rb, r['m']) in store:
                                        ok = True
                            elif ind['kind'] == 'noncoinc':
                                if j == 0 and frozenset((bb, cc)) in N:
                                    ok = True
                    if a == b and k == 0:
                        ok = False
            else:
                raise ValueError(f'unknown PROP rule {rule}')
            if not ok:
                raise ValueError(f'fact {fid} ({rule}) not justified')
            key = pk(a, b, k)
        else:
            raise ValueError('unknown fact type')
        store.add(key)
        byid[fid] = f
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        p, r = byid[c['prop']], byid[c['rel']]
        a1, b1, _ = prop_of(p, P)
        a2, b2, _ = rel_of(r, P)
        if {a1, b1} != {a2, b2}:
            raise ValueError('positivity pair mismatch')
    elif c['rule'] == 'self_orthogonal':
        a, b, _ = rel_of(byid[c['fact']], P)
        if a != b:
            raise ValueError('self-orthogonality mismatch')
    elif c['rule'] == 'noncoinc':
        a, b, k = prop_of(byid[c['fact']], P)
        if not (k == 0 and a != b and frozenset((a, b)) in N):
            raise ValueError('noncoinc mismatch')
    else:
        raise ValueError('unknown contradiction')
    return {'E': len(E), 'C': len(C), 'N': len(N)}


def main():
    d = sys.argv[1]
    out = None
    if '--json' in sys.argv:
        out = sys.argv[sys.argv.index('--json') + 1]
    res = {'ok': 0, 'failed': 0, 'fail': []}
    for fn in sorted(os.listdir(d)):
        if not fn.endswith('.json'):
            continue
        cert = json.load(open(os.path.join(d, fn)))
        try:
            verify(cert)
            res['ok'] += 1
        except Exception as ex:  # noqa: BLE001
            res['failed'] += 1
            res['fail'].append([fn, repr(ex)])
    print(json.dumps({'checked': res['ok'] + res['failed'], 'ok': res['ok'], 'failed': res['failed']}))
    if res['fail']:
        print(res['fail'][:20])
    if out:
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
