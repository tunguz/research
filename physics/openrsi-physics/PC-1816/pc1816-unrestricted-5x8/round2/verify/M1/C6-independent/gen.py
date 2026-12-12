#!/usr/bin/env python3
"""Independent CNF generator (verification of claim C6, track M1).

Written from the model semantics only (no code of the track is imported or copied).

Distinct-ray steered-basis model (nonmax/README.md §2-3), Alice settings x = 0..P-1, vertices (x, i):
  base rules  C4-free (distinct rays), <= 2 neighbours in another setting, no hexagon between two settings
              (distinct rays); Bob groups T1(u), T2(u,v) (edge), T3(u,v,w) (triangle on 3 settings);
              coverage of every Alice word: some u in the word is served and has a neighbour in the word,
              or a selected triangle disjoint from the word has a neighbour of each of its vertices in it;
              optional at-most-B over the group variables (own sequential counter, Sinz 2005).
  closure     metric-power closure, K = G^-1 Hermitian positive definite, steered vectors of a setting
              K-orthonormal, edge (u,v) <=> u^* v = 0.  Semantic variables
                R(a,b,m): a^* K^m b = 0 (R(a,b,0) for cross pairs is the edge variable)
                P(a,b,k): a = lam K^k b, lam != 0;  E(a): K a = mu a;  I(b,c), H(a,m,b,c,j): one-way aux.
              Schemas: set, pos, trans, chain, chaineig, eigR, eigP, pole, ind, hdef, perp (no distinct-ray
              schema; cross pairs in perp always need the independence witness I(b,c)).
No lex-leader symmetry breaking is added (the symmetry-free formula is a stronger statement).
"""
import itertools
import sys
import json
import gzip

ALL_CLOSURE = ('set', 'pos', 'trans', 'chain', 'chaineig', 'eigR', 'eigP', 'pole', 'ind', 'hdef', 'perp')


class Pool:
    def __init__(self):
        self.m = {}
        self.names = []

    def v(self, key):
        if key not in self.m:
            self.names.append(key)
            self.m[key] = len(self.names)
        return self.m[key]


def build(P, B=None, closure=ALL_CLOSURE, L=3, PM=2, PJ=2):
    V = [(x, i) for x in range(P) for i in range(3)]
    pool = Pool()
    sec = {}

    def add(s, c):
        sec.setdefault(s, []).append(list(c))

    def cross(u, v):
        return u[0] != v[0]

    def e(u, v):
        assert cross(u, v)
        if v < u:
            u, v = v, u
        return pool.v(('e', u, v))

    def R(a, b, m):
        assert a != b and abs(m) <= L
        if b < a:
            a, b = b, a
        if m == 0 and cross(a, b):
            return e(a, b)
        return pool.v(('R', a, b, m))

    def Pp(a, b, k):
        assert a != b and abs(k) <= L
        if b < a:
            a, b, k = b, a, -k
        return pool.v(('P', a, b, k))

    def E(a):
        return pool.v(('E', a))

    def I(b, c):
        if c < b:
            b, c = c, b
        return pool.v(('I', b, c))

    def H(a, m, b, c, j):
        # H(a,m,b,c,j) := R(a,b,m) and R(a,c,m+j);  identical to H(a,m+j,c,b,-j)
        if c < b:
            b, c, m, j = c, b, m + j, -j
        return pool.v(('H', a, m, b, c, j))

    # ------------------------------------------------------------------ base model
    for quad in itertools.combinations(V, 4):
        a, b, c, d = quad
        for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            pr = [(cyc[t], cyc[(t + 1) % 4]) for t in range(4)]
            if all(cross(p, q) for p, q in pr):
                add('base:C4', [-e(p, q) for p, q in pr])
    for u in V:
        for y in range(P):
            if y != u[0]:
                add('base:deg', [-e(u, (y, i)) for i in range(3)])
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            add('base:hex', [-e((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]])
    g1 = {u: pool.v(('g1', u)) for u in V}
    g2 = {}
    for u, v in itertools.combinations(V, 2):
        if cross(u, v):
            g2[(u, v)] = pool.v(('g2', u, v))
            add('base:grp', [-g2[(u, v)], e(u, v)])
    g3 = {}
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3:
            g3[T] = pool.v(('g3',) + T)
            for u, v in itertools.combinations(T, 2):
                add('base:grp', [-g3[T], e(u, v)])
    s = {u: pool.v(('s', u)) for u in V}
    for u in V:
        gs = [g1[u]] + [g for k, g in g2.items() if u in k] + [g for k, g in g3.items() if u in k]
        add('base:served', [-s[u]] + gs)
        for g in gs:
            add('base:served', [-g, s[u]])
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        W = set(word)
        lits = []
        for u in word:
            c = pool.v(('c', t, u))
            lits.append(c)
            add('base:cov', [-c, s[u]])
            add('base:cov', [-c] + [e(u, w) for w in word if w != u])
        for T, g in g3.items():
            if W & set(T):
                continue
            d = pool.v(('d', t, T))
            lits.append(d)
            add('base:cov', [-d, g])
            for q in T:
                add('base:cov', [-d] + [e(q, w) for w in word if w[0] != q[0]])
        add('base:cov', lits)
    groups = list(g1.values()) + list(g2.values()) + list(g3.values())
    if B is not None and B < len(groups):
        # sequential counter: at most B of groups true
        n, k = len(groups), B
        xs = groups
        S = [[pool.v(('cnt', i, j)) for j in range(k)] for i in range(n - 1)]
        if k == 0:
            for x in xs:
                add('card', [-x])
        else:
            add('card', [-xs[0], S[0][0]])
            for j in range(1, k):
                add('card', [-S[0][j]])
            for i in range(1, n - 1):
                add('card', [-xs[i], S[i][0]])
                add('card', [-S[i - 1][0], S[i][0]])
                for j in range(1, k):
                    add('card', [-xs[i], -S[i - 1][j - 1], S[i][j]])
                    add('card', [-S[i - 1][j], S[i][j]])
                add('card', [-xs[i], -S[i - 1][k - 1]])
            add('card', [-xs[n - 1], -S[n - 2][k - 1]])

    # ------------------------------------------------------------------ closure
    rng = range(-L, L + 1)
    cl = set(closure)
    if 'set' in cl:
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2):
                add('set', [R((x, i), (x, j), 1)])
    if 'pos' in cl:
        for a, b in itertools.combinations(V, 2):
            for k in rng:
                for m in rng:
                    add('pos', [-Pp(a, b, k), -R(a, b, m)])
    if 'trans' in cl:
        for a, b, c in itertools.permutations(V, 3):
            for k in rng:
                for q in rng:
                    if abs(q - k) <= L:
                        add('trans', [-Pp(a, b, k), -R(b, c, q), R(a, c, q - k)])
    if 'chain' in cl:
        seen = set()
        for a, b, c in itertools.permutations(V, 3):
            for k in rng:
                for l in rng:
                    if abs(k + l) <= L:
                        cc = frozenset([-Pp(a, b, k), -Pp(b, c, l), Pp(a, c, k + l)])
                        if cc not in seen:
                            seen.add(cc)
                            add('chain', sorted(cc))
    if 'chaineig' in cl:
        for a, b in itertools.combinations(V, 2):
            for k, k2 in itertools.combinations(rng, 2):
                add('chaineig', [-Pp(a, b, k), -Pp(a, b, k2), E(a)])
                add('chaineig', [-Pp(a, b, k), -Pp(a, b, k2), E(b)])
    if 'eigR' in cl:
        for b, c in itertools.permutations(V, 2):
            for q in rng:
                for q2 in rng:
                    if q != q2:
                        add('eigR', [-E(b), -R(b, c, q), R(b, c, q2)])
    if 'eigP' in cl:
        for a, b in itertools.permutations(V, 2):
            for k in rng:
                add('eigP', [-E(b), -Pp(a, b, k), E(a)])
                for k2 in rng:
                    if k2 != k:
                        add('eigP', [-E(b), -Pp(a, b, k), Pp(a, b, k2)])
    if 'pole' in cl:
        for x in range(P):
            for k in range(3):
                i, l = [t for t in range(3) if t != k]
                Xi, Xl, Xk = (x, i), (x, l), (x, k)
                for d in V:
                    if d in (Xi, Xl):
                        continue
                    for p in rng:
                        if d == Xk:
                            if p != 1:
                                add('pole', [-R(d, Xi, p), -R(d, Xl, p), E(Xk)])
                        elif abs(1 - p) <= L:
                            add('pole', [-R(d, Xi, p), -R(d, Xl, p), Pp(d, Xk, 1 - p)])
    if 'ind' in cl:
        for b, c in itertools.combinations(V, 2):
            if cross(b, c):
                for r in rng:
                    add('ind', [-R(b, c, r), I(b, c)])
    if 'hdef' in cl or 'perp' in cl:
        for b, c in itertools.combinations(V, 2):
            for j in range(-PJ, PJ + 1):
                if not cross(b, c) and j == 0:
                    continue
                mem = [(a, m) for a in V if a not in (b, c) for m in range(-PM, PM + 1) if abs(m + j) <= PM]
                if len(mem) < 2:
                    continue
                if 'hdef' in cl:
                    for a, m in mem:
                        add('hdef', [-R(a, b, m), -R(a, c, m + j), H(a, m, b, c, j)])
                if 'perp' in cl:
                    wit = [-I(b, c)] if cross(b, c) else []
                    for (a, m), (d, p) in itertools.combinations(mem, 2):
                        if a == d:
                            concl = E(a)
                        elif abs(p - m) <= L:
                            concl = Pp(a, d, p - m)
                        else:
                            continue
                        add('perp', [-H(a, m, b, c, j), -H(d, p, b, c, j)] + wit + [concl])
    return pool, sec


def write_dimacs(fn, pool, sec, comment=''):
    allc = [c for k in sec for c in sec[k]]
    op = gzip.open if fn.endswith('.gz') else open
    with op(fn, 'wt') as f:
        f.write(f'c {comment}\n')
        f.write(f'p cnf {len(pool.names)} {len(allc)}\n')
        for c in allc:
            f.write(' '.join(map(str, c)) + ' 0\n')
    return len(allc)


if __name__ == '__main__':
    P = int(sys.argv[1])
    B = None if sys.argv[2] == 'all' else int(sys.argv[2])
    out = sys.argv[3]
    pool, sec = build(P, B)
    n = write_dimacs(out, pool, sec, f'C6 independent: P={P} B={sys.argv[2]} base+closure, no lex, no cores')
    print(json.dumps({'P': P, 'B': sys.argv[2], 'vars': len(pool.names), 'clauses': n,
                      'sections': {k: len(v) for k, v in sec.items()}}))
