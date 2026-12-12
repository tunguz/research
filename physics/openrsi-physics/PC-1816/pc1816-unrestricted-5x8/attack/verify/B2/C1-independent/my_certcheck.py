#!/usr/bin/env python3
"""My own step checker for the track's 25 certificates (semantics re-derived here, not B1's checker).

REL(a,b,m): s_a^* K^m s_b = 0 (symmetric).  PROP(a,b,k): s_a ∝ K^k s_b (PROP(b,a,-k) equivalent).
Accepted steps:
  setting   REL(a,b,1), a != b same setting, no premises
  edge      REL(a,b,0), {a,b} an edge of the certificate's edge list (which must equal the core)
  transfer  premises PROP(a,b,k) (either orientation) and REL(a,c,m) -> REL(b,c,m+k)
  chain     premises PROP(a,b,k), PROP(b,c,l) (any orientations) -> PROP(a,c,k+l)
  perp      premises REL(y,p,n_p), REL(y,q,n_q), REL(z,p,n_p'), REL(z,q,n_q') with n_q-n_p = n_q'-n_p',
            independence REL(p,q,.) with p != q  -> PROP(y,z,n_p'-n_p)
            (K^{n_p} s_y and K^{n_p'} s_z both lie on the line {s_p, K^{n_q-n_p} s_q}^perp)
  eigen     premise PROP(y,y,k'), k' != 0 -> PROP(y,y,k) for any k
contradiction: self_orthogonal REL(a,a,m); positivity PROP(a,b,k) & REL(a,b,m) (any orientation).
"""
import glob
import json
import os
import sys


def T(v):
    return tuple(v)


def main():
    cdir, state = sys.argv[1], sys.argv[2]
    cores = json.load(open(state))['cores']
    results = []
    allok = True
    for k, C in enumerate(cores):
        f = os.path.join(cdir, f'B2_core{k:03d}.json')
        cert = json.load(open(f))
        errs = []
        core_set = {frozenset((T(u), T(v))) for u, v in C}
        cert_set = {frozenset((T(u), T(v))) for u, v in cert['edges']}
        if core_set != cert_set:
            errs.append('certificate edge list differs from core')
        if cert.get('method') != 'combinatorial':
            errs.append('method not combinatorial')
        if cert.get('assumptions', {}).get('distinct_rays'):
            errs.append('distinct_rays assumed')
        facts = {}
        rel_used_kinds = set()

        def rel_of(fid):
            F = facts.get(fid)
            if F is None or F['type'] != 'REL':
                return None
            return (T(F['a']), T(F['b']), F['m'])

        def prop_of(fid):
            F = facts.get(fid)
            if F is None or F['type'] != 'PROP':
                return None
            return (T(F['a']), T(F['b']), F['k'])

        def props_oriented(p):
            a, b, kk = p
            return [(a, b, kk), (b, a, -kk)]

        def rel_has(r, a, b, m):
            ra, rb, rm = r
            return rm == m and ({ra, rb} == {a, b}) and (a != b or ra == rb == a)

        for F in cert['facts']:
            fid = F['id']
            rule = F['rule']
            rel_used_kinds.add(rule)
            ok = False
            if F['type'] == 'REL':
                a, b, m = T(F['a']), T(F['b']), F['m']
                if rule == 'setting':
                    ok = a != b and a[0] == b[0] and m == 1
                elif rule == 'edge':
                    ok = m == 0 and frozenset((a, b)) in cert_set
                elif rule == 'transfer':
                    ps = F['premises']
                    if len(ps) == 2:
                        for i0, i1 in ((0, 1), (1, 0)):
                            p = prop_of(ps[i0])
                            r = rel_of(ps[i1])
                            if p is None or r is None:
                                continue
                            for (pa, pb, pk) in props_oriented(p):
                                ra, rb, rm = r
                                for (x, c) in ((ra, rb), (rb, ra)):
                                    if x == pa:
                                        # REL(pa, c, rm) -> REL(pb, c, rm + pk)
                                        if rm + pk == m and {pb, c} == {a, b} and (pb == c) == (a == b):
                                            ok = True
            elif F['type'] == 'PROP':
                a, b, kk = T(F['a']), T(F['b']), F['k']
                if rule == 'chain':
                    ps = F['premises']
                    if len(ps) == 2:
                        p1, p2 = prop_of(ps[0]), prop_of(ps[1])
                        if p1 and p2:
                            for (x1, y1, k1) in props_oriented(p1):
                                for (x2, y2, k2) in props_oriented(p2):
                                    if y1 == x2 and (x1, y2, k1 + k2) in props_oriented((a, b, kk)):
                                        ok = True
                elif rule == 'eigen':
                    ps = F['premises']
                    p = prop_of(ps[0]) if ps else None
                    ok = p is not None and p[0] == p[1] == a == b and p[2] != 0
                elif rule == 'perp':
                    ps = F['premises']
                    pair = [T(F['pair'][0]), T(F['pair'][1])]
                    ind = F.get('indep', {})
                    pp, qq = pair
                    indok = False
                    if ind.get('kind') == 'rel':
                        r = rel_of(ind['fact'])
                        indok = r is not None and pp != qq and {r[0], r[1]} == {pp, qq}
                    rels = [rel_of(x) for x in ps]
                    if indok and all(r is not None for r in rels):
                        def pw(y):
                            # all (n_p, n_q) with REL(y,p,n_p), REL(y,q,n_q) among the premises
                            P_, Q_ = set(), set()
                            for r in rels:
                                ra, rb, rm = r
                                for (s1, s2) in ((ra, rb), (rb, ra)):
                                    if s1 == y and s2 == pp:
                                        P_.add(rm)
                                    if s1 == y and s2 == qq:
                                        Q_.add(rm)
                            return [(x1, x2) for x1 in P_ for x2 in Q_]
                        # generalized perp: K^{n_p} s_y lies in {s_p, K^{n_q-n_p} s_q}^perp (a line, since any
                        # REL(p,q,.) makes s_p and K^d s_q independent for every d); same delta -> proportional
                        ok = any(nq1 - np1 == nq2 - np2 and np2 - np1 == kk
                                 for (np1, nq1) in pw(a) for (np2, nq2) in pw(b))
            if not ok:
                errs.append(f'step {fid} ({F["type"]} {rule}) not justified')
            facts[fid] = F
        con = cert['contradiction']
        cok = False
        if con['rule'] == 'self_orthogonal':
            r = rel_of(con['fact'])
            cok = r is not None and r[0] == r[1]
        elif con['rule'] == 'positivity':
            p, r = prop_of(con['prop']), rel_of(con['rel'])
            cok = p is not None and r is not None and {p[0], p[1]} == {r[0], r[1]}
        if not cok:
            errs.append('contradiction not justified')
        ok = not errs
        allok &= ok
        results.append({'core': k, 'ok': ok, 'errors': errs[:5], 'n_facts': len(cert['facts']),
                        'rules': sorted(rel_used_kinds), 'contradiction': con['rule']})
        print(results[-1], flush=True)
    json.dump({'all_ok': allok, 'n_ok': sum(r['ok'] for r in results), 'per_core': results},
              open(sys.argv[3], 'w'), indent=1)
    print('ALL CERTIFICATES STEP-CHECKED' if allok else 'SOME CERTIFICATE FAILED')


if __name__ == '__main__':
    main()
