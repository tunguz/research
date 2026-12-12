#!/usr/bin/env python3
"""Third, independently written checker of the replicate COMBINATORIAL certificates
(verifier C5-independent).  Standard library only.

Semantics (K Hermitian positive definite 3x3; all vectors nonzero):
   REL(a,b,m)  :  a^* K^m b = 0          (symmetric in a,b)
   PROP(a,b,k) :  a = c K^k b, c != 0    (equivalent to PROP(b,a,-k))
A fact is accepted only if it follows from facts ESTABLISHED EARLIER in the certificate by one of
these valid inferences (orientation and premise order are searched, field hints are ignored except
the cited premise ids, which must all be earlier facts):
   setting : REL(a,b,1), a != b in one setting (outcomes of one Alice setting are K-orthogonal)
   edge    : REL(a,b,0) for an edge of the certified core
   transfer: PROP(x,y,k) & REL(y,t,q)  =>  REL(x,t,q-k)
   chain   : PROP(x,y,k) & PROP(y,z,l) =>  PROP(x,z,k+l)
   eigen   : PROP(a,a,k), k != 0        =>  PROP(a,a,1)      (K^k, K share eigenvectors as K > 0)
   perp    : REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j) cited, b != c, and SOME earlier
             REL(b,c,r) (which makes b and K^j c independent)  =>  PROP(a,d,p-m)
Contradiction: REL(a,a,m) established, or PROP(a,b,k) and REL(a,b,m) both established.
The certificate edges must equal the blocked core exactly; the distinct-ray assumption is refused.
usage: my_cert_check.py   (checks the four replicate runs; writes my_cert_check.json)
"""
import json
import os
import sys


def T(v):
    return (int(v[0]), int(v[1]))


def check(cert, core, P):
    if cert.get('method') != 'combinatorial':
        return 'not combinatorial'
    if cert.get('assumptions', {}).get('distinct_rays'):
        return 'distinct-ray assumption used'
    E = {frozenset((T(u), T(v))) for u, v in cert['edges']}
    if E != core:
        return 'edges differ from the core'
    rel = {}    # id -> (a, b, m)
    prop = {}   # id -> (a, b, k)
    relpairs = set()

    def rel_forms(i):
        a, b, m = rel[i]
        return [(a, b, m), (b, a, m)]

    def prop_forms(i):
        a, b, k = prop[i]
        return [(a, b, k), (b, a, -k)]

    def ok_vertex(v):
        return 0 <= v[0] < P and 0 <= v[1] < 3

    for f in cert['facts']:
        i = f['id']
        if i in rel or i in prop:
            return f'duplicate id {i}'
        prem = f['premises']
        if any(q not in rel and q not in prop for q in prem):
            return f'fact {i}: premise not established earlier'
        a, b = T(f['a']), T(f['b'])
        if not (ok_vertex(a) and ok_vertex(b)):
            return f'fact {i}: bad vertex'
        rule = f['rule']
        if f['type'] == 'REL':
            m = int(f['m'])
            if rule == 'setting':
                good = (a[0] == b[0] and a[1] != b[1] and m == 1)
            elif rule == 'edge':
                good = (frozenset((a, b)) in E and m == 0)
            elif rule == 'transfer':
                good = False
                if len(prem) == 2:
                    for pp, rr in ((prem[0], prem[1]), (prem[1], prem[0])):
                        if pp in prop and rr in rel:
                            for (x, y, k) in prop_forms(pp):
                                for (s, t, q) in rel_forms(rr):
                                    if s == y and q - k == m and {x, t} == {a, b} and (x, t) in ((a, b), (b, a)):
                                        good = True
            else:
                return f'fact {i}: REL rule {rule} not accepted'
            if not good:
                return f'fact {i}: {rule} does not follow'
            rel[i] = (a, b, m)
            relpairs.add(frozenset((a, b)))
        elif f['type'] == 'PROP':
            k = int(f['k'])
            if rule == 'chain':
                good = False
                if len(prem) == 2 and all(q in prop for q in prem):
                    for p1, p2 in ((prem[0], prem[1]), (prem[1], prem[0])):
                        for (x, y, k1) in prop_forms(p1):
                            for (y2, z, k2) in prop_forms(p2):
                                if y == y2 and ((x, z, k1 + k2) == (a, b, k) or (z, x, -(k1 + k2)) == (a, b, k)):
                                    good = True
            elif rule == 'eigen':
                good = (len(prem) == 1 and prem[0] in prop and prop[prem[0]][0] == prop[prem[0]][1]
                        and prop[prem[0]][2] != 0 and a == b == prop[prem[0]][0] and k == 1)
            elif rule == 'perp':
                good = False
                if len(prem) == 4 and all(q in rel for q in prem):
                    import itertools
                    for order in itertools.permutations(prem):
                        f1, f2, f3, f4 = [rel_forms(q) for q in order]
                        for (x1, b1, m1) in f1:            # REL(a, b, m)
                            if x1 != a:
                                continue
                            for (x2, c1, n1) in f2:        # REL(a, c, m+j)
                                if x2 != a:
                                    continue
                                for (x3, b3, p1) in f3:    # REL(d, b, p)
                                    if x3 != b or b3 != b1:
                                        continue
                                    for (x4, c4, q1) in f4:  # REL(d, c, p+j)
                                        if x4 != b or c4 != c1:
                                            continue
                                        if b1 == c1:
                                            continue
                                        if n1 - m1 != q1 - p1:
                                            continue
                                        if k != p1 - m1:
                                            continue
                                        if frozenset((b1, c1)) not in relpairs:
                                            continue
                                        good = True
                                    if good:
                                        break
                                if good:
                                    break
                            if good:
                                break
                        if good:
                            break
            else:
                return f'fact {i}: PROP rule {rule} not accepted'
            if not good:
                return f'fact {i}: {rule} does not follow'
            prop[i] = (a, b, k)
        else:
            return f'fact {i}: unknown type'
    c = cert['contradiction']
    if c['rule'] == 'self_orthogonal':
        if c.get('fact') in rel and rel[c['fact']][0] == rel[c['fact']][1]:
            return None
        return 'self_orthogonal contradiction not established'
    if c['rule'] == 'positivity':
        if c.get('prop') in prop and c.get('rel') in rel:
            pa, pb, _ = prop[c['prop']]
            ra, rb, _ = rel[c['rel']]
            if frozenset((pa, pb)) == frozenset((ra, rb)):
                return None
        return 'positivity contradiction not established'
    return f'contradiction rule {c["rule"]} not accepted'


def main():
    HERE = os.path.dirname(os.path.abspath(__file__))
    TR = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11'))
    res = {}
    tot = ok = 0
    for n in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        d = os.path.join(TR, 'runs', n)
        st = json.load(open(os.path.join(d, 'state.json')))
        fails = []
        for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
            cert = json.load(open(os.path.join(d, 'certificates', info['cert_file'])))
            core = {frozenset((T(u), T(v))) for u, v in C}
            err = check(cert, core, st['P'])
            tot += 1
            if err is None and cert['source']['core_index'] == k:
                ok += 1
            else:
                fails.append((k, err))
        res[n] = {'cores': len(st['cores']), 'failures': fails}
        print(n, res[n], flush=True)
    # mutation controls: corrupt one fact per certificate in a few ways; all must be rejected
    import random
    rnd = random.Random(5)
    muts = rej = 0
    for n in ('rep_glucose4_snone', 'rep_cadical195_s1'):
        d = os.path.join(TR, 'runs', n)
        st = json.load(open(os.path.join(d, 'state.json')))
        for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
            base = json.load(open(os.path.join(d, 'certificates', info['cert_file'])))
            core = {frozenset((T(u), T(v))) for u, v in C}
            for t in range(6):
                cert = json.loads(json.dumps(base))
                kind = t % 3
                if kind == 0:      # drop one edge from the certified/blocked core (claims a smaller core)
                    e = rnd.choice(sorted(core, key=sorted))
                    core2 = core - {e}
                    cert['edges'] = [x for x in cert['edges'] if frozenset((T(x[0]), T(x[1]))) != e]
                    err = check(cert, core2, st['P'])
                elif kind == 1:    # shift the exponent of a derived fact
                    der = [f for f in cert['facts'] if f['rule'] in ('transfer', 'perp', 'chain')]
                    f = rnd.choice(der)
                    if 'm' in f:
                        f['m'] += rnd.choice([-1, 1])
                    else:
                        f['k'] += rnd.choice([-1, 1])
                    err = check(cert, core, st['P'])
                else:              # redirect the contradiction to a different (wrong) fact
                    c = cert['contradiction']
                    ids = [f['id'] for f in cert['facts']]
                    if c['rule'] == 'positivity':
                        c['rel'] = rnd.choice([x for x in ids if x != c['rel']])
                    else:
                        c['fact'] = rnd.choice([x for x in ids if x != c['fact']])
                    err = check(cert, core, st['P'])
                muts += 1
                if err is not None:
                    rej += 1
    res['totals'] = {'checked': tot, 'ok': ok, 'mutations': muts, 'mutations_rejected': rej}
    print(json.dumps(res['totals']))
    with open(os.path.join(HERE, 'my_cert_check.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
