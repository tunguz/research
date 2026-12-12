#!/usr/bin/env python3
"""Independent re-implementation of the metric-power propagation (follow-up README, 'Exact
contradictions for candidate incidence graphs'), written from the README's mathematics, with a
derivation trace so that contradictions can be read and checked by hand.

Steered vectors s_v (v = (x,i)); K Hermitian positive definite.
  O(a,b,m):  s_a^* K^m s_b = 0        (symmetric: O(b,a,m))
  Q(a,b,k):  s_a is proportional to K^k s_b   (Q(b,a,-k))
Axioms: same setting -> O(a,b,1) (K-orthonormal basis); input edge -> O(a,b,0); Q(a,a,0).
Rules:
  positivity:  O(a,b,m) & Q(a,b,k)  ->  s_b^* K^(m+k) s_b = 0, impossible.
  distinct:    Q(a,b,0), a != b  -> contradiction (only with the distinct-ray assumption)
  transport:   Q(a,b,k) & O(b,c,q) -> O(a,c,q-k);  Q(a,b,k) & Q(b,c,j) -> Q(a,c,k+j)
  perp:        O(a,b,m) & O(a,c,n) give K^m s_a perpendicular to s_b and K^(n-m) s_c; if those
               two are independent (b,c distinct and n=m under distinct rays, or O(b,c,r) for
               some r, which forbids s_b ~ K^j s_c), K^m s_a spans their unique common
               perpendicular; a second vertex d with O(d,b,p), O(d,c,p+n-m) gives Q(a,d,p-m).
Exponents are kept within |e| <= L.
"""
import itertools
import json
import sys


def run(P, edges, L=4, distinct=True, trace=False):
    V = [(x, i) for x in range(P) for i in range(3)]
    O, Q = {}, {}   # fact -> reason

    def addO(a, b, m, why):
        if abs(m) > L:
            return False
        new = False
        for f in ((a, b, m), (b, a, m)):
            if f not in O:
                O[f] = why
                new = True
        return new

    def addQ(a, b, k, why):
        if abs(k) > L:
            return False
        new = False
        for f in ((a, b, k), (b, a, -k)):
            if f not in Q:
                Q[f] = why
                new = True
        return new

    for a in V:
        addQ(a, a, 0, 'axiom')
    for a, b in itertools.combinations(V, 2):
        if a[0] == b[0]:
            addO(a, b, 1, 'same setting')
    for u, v in edges:
        addO(tuple(u), tuple(v), 0, 'edge')

    def contradiction():
        for (a, b, m) in O:
            for k in range(-L, L + 1):
                if (a, b, k) in Q:
                    return ('positivity', (a, b, m), O[(a, b, m)], (a, b, k), Q[(a, b, k)])
        if distinct:
            for (a, b, k) in Q:
                if k == 0 and a != b:
                    return ('distinct', (a, b), Q[(a, b, k)])
        return None

    while True:
        c = contradiction()
        if c is not None:
            return c, O, Q
        changed = False
        # transport
        for (a, b, k) in list(Q):
            if a == b and k == 0:
                continue
            for (b2, c, q) in list(O):
                if b2 == b and addO(a, c, q - k, ('transport-O', (a, b, k), (b, c, q))):
                    changed = True
            for (b2, c, j) in list(Q):
                if b2 == b and addQ(a, c, k + j, ('transport-Q', (a, b, k), (b, c, j))):
                    changed = True
        # perp
        Ol = list(O)
        for b, c in itertools.combinations(V, 2):
            bc_orth = any((b, c, r) in O for r in range(-L, L + 1))
            hits = {}
            for a in V:
                for m in range(-L, L + 1):
                    if (a, b, m) not in O:
                        continue
                    for n in range(-L, L + 1):
                        if (a, c, n) not in O:
                            continue
                        if (distinct and m == n) or bc_orth:
                            hits.setdefault(n - m, []).append((a, m, n))
            for r, lst in hits.items():
                for (a, m, n), (d, p, pn) in itertools.combinations(lst, 2):
                    if addQ(a, d, p - m, ('perp', b, c, (a, m, n), (d, p, pn))):
                        changed = True
        if not changed:
            return None, O, Q


def main():
    path = sys.argv[1]
    P = int(sys.argv[2])
    cores = json.load(open(path))['cores']
    out = {}
    for distinct in (True, False):
        hit = []
        det = {}
        for k, C in enumerate(cores):
            c, O, Q = run(P, C, 4, distinct)
            if c is not None:
                hit.append(k)
                det[k] = str(c)
        out['distinct' if distinct else 'coincident_allowed'] = {'excluded': hit, 'details': det}
        print('distinct' if distinct else 'coincident allowed', hit, flush=True)
    json.dump(out, open(sys.argv[3], 'w'), indent=1)


if __name__ == '__main__':
    main()
