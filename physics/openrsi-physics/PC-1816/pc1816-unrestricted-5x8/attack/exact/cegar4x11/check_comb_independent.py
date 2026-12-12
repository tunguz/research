#!/usr/bin/env python3
"""Second, independently written checker for COMBINATORIAL core certificates (track B2).
Standard library only; shares no code with track B1's engine or checker.

Statement certified for a core E (edges between Alice outcomes (x, i), x != y):
  there is no Hermitian positive-definite 3x3 matrix K and no nonzero vectors X_{x,i} in C^3 with
    X_{x,i}^* K X_{x,j} = 0  (i != j)   and   u^* v = 0 for every edge (u, v) in E.
  (Steering picture: K = G^{-1}, X = steered vectors; an edge = G-adjacency.)

Facts:  REL(a, b, m):  a^* K^m b = 0          (symmetric in a, b)
        PROP(a, b, k): a = c K^k b, c != 0      (equivalently PROP(b, a, -k))
Accepted rules (each derivation step is re-justified here):
  setting   REL(X_i, X_j, 1) for i != j in one setting                   (K-orthogonality)
  edge      REL(u, v, 0) for an edge of E
  transfer  PROP(a,b,k), REL(b,c,q)  =>  REL(a,c,q-k)        [a^*K^(q-k)c = conj(c0) b^*K^q c = 0]
  chain     PROP(a,b,k), PROP(b,c,l) =>  PROP(a,c,k+l)
  eigen     PROP(a,a,k), k != 0      =>  PROP(a,a,1)          [K, K^k share eigenspaces, K > 0]
  perp      REL(a,b,m), REL(a,c,m+j), REL(d,b,p), REL(d,c,p+j), REL(b,c,r) established, b != c
            =>  PROP(a,d,p-m)
            [K^m a and K^p d are nonzero and orthogonal to b and K^j c; these two are independent,
             since b = t K^j c would give b^*K^r c = conj(t) c^*K^(j+r) c != 0; so the
             orthogonal complement is a line]
Contradictions: REL(a,a,m) (a^*K^m a > 0), or PROP and REL on the same pair {a, b}
  (a = c0 K^k b and a^*K^m b = 0 give conj(c0) b^*K^(k+m) b = 0).
Certificates relying on the distinct-ray assumption are REJECTED by this checker.

usage: check_comb_independent.py STATE_JSON CERT_DIR
"""
import json
import os
import sys


def V(x):
    return (int(x[0]), int(x[1]))


class Bad(Exception):
    pass


def req(c, msg):
    if not c:
        raise Bad(msg)


def check(cert, core_edges, P):
    req(cert.get('method') == 'combinatorial', 'not a combinatorial certificate')
    req(int(cert['P']) == P, 'wrong P')
    req(not cert['assumptions'].get('distinct_rays'), 'uses the distinct-ray assumption')
    E = {frozenset((V(u), V(v))) for u, v in cert['edges']}
    req(E == core_edges, 'certificate edges differ from the blocked core')
    for e in E:
        u, v = tuple(e)
        req(u[0] != v[0], 'edge inside a setting')
        req(all(0 <= w[0] < P and 0 <= w[1] < 3 for w in e), 'vertex out of range')
    rel = {}    # id -> (frozenset{a,b}, m, a, b)
    prop = {}   # id -> (a, b, k)
    for f in cert['facts']:
        i = f['id']
        req(i not in rel and i not in prop, 'duplicate id')
        for q in f['premises']:
            req(q in rel or q in prop, f'fact {i}: premise {q} not established before')
        a, b = V(f['a']), V(f['b'])
        req(all(0 <= w[0] < P and 0 <= w[1] < 3 for w in (a, b)), f'fact {i}: vertex out of range')
        r = f['rule']
        if f['type'] == 'REL':
            m = int(f['m'])
            if r == 'setting':
                req(a[0] == b[0] and a[1] != b[1] and m == 1 and not f['premises'], f'fact {i}: bad setting fact')
            elif r == 'edge':
                req(frozenset((a, b)) in E and m == 0 and not f['premises'], f'fact {i}: not an edge')
            elif r == 'transfer':
                req(len(f['premises']) == 2, f'fact {i}: transfer arity')
                p_id, r_id = f['premises']
                req(p_id in prop and r_id in rel, f'fact {i}: transfer premise types')
                pa, pb, pk = prop[p_id]
                ok = False
                for (x, y, k) in ((pa, pb, pk), (pb, pa, -pk)):          # x = c K^k y
                    pair, q, ra, rb = rel[r_id]
                    for (s, t) in ((ra, rb), (rb, ra)):                     # s^* K^q t = 0
                        if s == y and q - k == m and frozenset((x, t)) == frozenset((a, b)):
                            ok = True
                req(ok, f'fact {i}: transfer does not follow')
            else:
                raise Bad(f'fact {i}: unknown REL rule {r}')
            rel[i] = (frozenset((a, b)), m, a, b)
        elif f['type'] == 'PROP':
            k = int(f['k'])
            req(not (a == b and k == 0), f'fact {i}: trivial PROP')
            if r == 'chain':
                req(len(f['premises']) == 2, f'fact {i}: chain arity')
                p1, p2 = f['premises']
                req(p1 in prop and p2 in prop, f'fact {i}: chain premise types')
                A1, B1, K1 = prop[p1]
                A2, B2, K2 = prop[p2]
                ok = False
                for (x1, y1, k1) in ((A1, B1, K1), (B1, A1, -K1)):
                    for (x2, y2, k2) in ((A2, B2, K2), (B2, A2, -K2)):
                        if y1 == x2:
                            for (s, t, kk) in ((x1, y2, k1 + k2), (y2, x1, -(k1 + k2))):
                                if (s, t, kk) == (a, b, k):
                                    ok = True
                req(ok, f'fact {i}: chain does not follow')
            elif r == 'eigen':
                req(len(f['premises']) == 1 and f['premises'][0] in prop, f'fact {i}: eigen premise')
                A1, B1, K1 = prop[f['premises'][0]]
                req(A1 == B1 and K1 != 0 and a == b == A1 and k == 1, f'fact {i}: eigen does not follow')
            elif r == 'perp':
                req(len(f['premises']) == 4 and all(q in rel for q in f['premises']), f'fact {i}: perp premises')
                bb, cc = V(f['pair'][0]), V(f['pair'][1])
                j = int(f['j'])
                req(bb != cc, f'fact {i}: perp pair not distinct')
                ind = f['indep']
                req(ind.get('kind') == 'rel' and ind.get('fact') in rel, f'fact {i}: independence must be a REL fact')
                req(rel[ind['fact']][0] == frozenset((bb, cc)), f'fact {i}: independence fact is not about the pair')

                def expo(q, x, y):
                    pair, mm, _, _ = rel[q]
                    req(pair == frozenset((x, y)), f'fact {i}: perp premise {q} is not about {x},{y}')
                    return mm
                # conclusion PROP(a, d, k) with a = fact.a, d = fact.b
                m1 = expo(f['premises'][0], a, bb)
                n1 = expo(f['premises'][1], a, cc)
                p1 = expo(f['premises'][2], b, bb)
                q1 = expo(f['premises'][3], b, cc)
                req(n1 - m1 == j and q1 - p1 == j, f'fact {i}: perp exponent pattern')
                req(k == p1 - m1, f'fact {i}: perp conclusion exponent')
                req(not (a == b and m1 == p1), f'fact {i}: perp trivial')
            else:
                raise Bad(f'fact {i}: unknown PROP rule {r}')
            prop[i] = (a, b, k)
        else:
            raise Bad(f'fact {i}: unknown type')
    c = cert['contradiction']
    if c['rule'] == 'self_orthogonal':
        req(c['fact'] in rel, 'contradiction fact missing')
        _, _, a, b = rel[c['fact']]
        req(a == b, 'not a self-orthogonality')
    elif c['rule'] == 'positivity':
        req(c['prop'] in prop and c['rel'] in rel, 'contradiction facts missing')
        pa, pb, _ = prop[c['prop']]
        req(frozenset((pa, pb)) == rel[c['rel']][0] and pa != pb, 'PROP and REL on different pairs')
    else:
        raise Bad(f'contradiction rule {c["rule"]} not accepted')
    return len(cert['facts'])


def main(argv):
    st = json.load(open(argv[0]))
    cdir = argv[1]
    P = st['P']
    ok = 0
    out = []
    for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
        cert = json.load(open(os.path.join(cdir, info['cert_file'])))
        core = {frozenset((V(u), V(v))) for u, v in C}
        try:
            n = check(cert, core, P)
            ok += 1
            out.append(f'core {k:3d}: {len(core):2d} edges, {n:3d} facts, contradiction {cert["contradiction"]["rule"]}: OK')
        except (Bad, KeyError, ValueError, TypeError) as ex:
            out.append(f'core {k:3d}: FAIL {ex}')
    print('\n'.join(out))
    print(json.dumps({'checked': len(st['cores']), 'ok': ok}))
    return 0 if ok == len(st['cores']) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
