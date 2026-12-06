#!/usr/bin/env python3
"""Exact symbolic obstructions for G-adjacency graphs (any Schmidt-rank-3 state).

Steering picture: Alice's steered vectors of one setting are K-orthonormal
(K = G^{-1} > 0); an edge u ~ v means u^* v = 0.  All facts are kept as
relations  a^* K^m b = 0  between vertices, plus identities  a ∝ K^n b.

Rules (each is a theorem for every positive-definite K):
  R0  part-mates: X_i^* K X_j = 0; edges: u^* v = 0.
  R1  two vectors b != c have a unique K^m-perpendicular: K^{-m} perp(b, c).
      So if a is K^m-orthogonal and d is K^p-orthogonal to the same pair (b, c)
      of distinct vectors, then a ∝ K^{p-m} d.
  R2  a^* K^n a > 0 for every integer n: a relation a^* K^n a = 0 is a
      contradiction (this covers a vertex forced onto a part-mate, a vector
      K^m-orthogonal to a whole part, and pole chains such as v ∝ K^2 w, v ⊥ w).
  R3  distinct vertices of one setting are distinct rays (a basis), and
      K^n X_i ∝ X_j with i != j contradicts R0+R2.
A returned contradiction is a rigorous unrealizability proof for the
listed edges.  'distinct' optionally asserts that all vertices are distinct
rays (needed by R1 when b, c are from different settings).
"""
import itertools


class Deducer:
    def __init__(self, P, edges, distinct_all=True):
        self.P = P
        self.V = [(x, i) for x in range(P) for i in range(3)]
        self.parent = {v: v for v in self.V}
        self.off = {v: 0 for v in self.V}          # v ∝ K^off[v] parent[v]
        self.rel = set()                           # (a, b, m) with a, b roots, a <= b
        self.distinct_all = distinct_all
        self.why = []
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2):
                self.add((x, i), (x, j), 1)
        for u, v in edges:
            self.add(tuple(u), tuple(v), 0)

    def find(self, v):
        if self.parent[v] == v:
            return v, 0
        r, o = self.find(self.parent[v])
        self.parent[v] = r
        self.off[v] = self.off[v] + o
        return r, self.off[v]

    def add(self, a, b, m):
        ra, oa = self.find(a)
        rb, ob = self.find(b)
        # a = K^oa ra, b = K^ob rb : a^* K^m b = ra^* K^{oa+m+ob} rb
        n = oa + m + ob
        if ra == rb:
            raise Contradiction(f'{a} and {b} give a vector with x^* K^{n} x = 0')
        key = (ra, rb, n) if ra <= rb else (rb, ra, n)
        if key not in self.rel:
            self.rel.add(key)
            return True
        return False

    def union(self, a, d, n):
        """a ∝ K^n d."""
        ra, oa = self.find(a)
        rd, od = self.find(d)
        # a = K^oa ra, d = K^od rd, a = K^n d  =>  ra = K^{n + od - oa} rd
        k = n + od - oa
        if ra == rd:
            if k != 0:
                # ra ∝ K^k ra: ra is an eigenvector of K; not a contradiction by itself
                return False
            return False
        if ra[0] == rd[0] and self.distinct_all:
            # two vertices of one setting identified up to a power of K:
            # X_i ∝ K^k X_j with X_i^* K X_j = 0 gives X_j^* K^{k+1} X_j = 0
            raise Contradiction(f'{ra} ∝ K^{k} {rd} inside one setting')
        if k == 0 and self.distinct_all:
            raise Contradiction(f'{ra} and {rd} would be the same ray')
        self.parent[ra] = rd
        self.off[ra] = k
        rels = list(self.rel)
        self.rel = set()
        for (p, q, m) in rels:
            self.add(p, q, m)
        return True

    def close(self, max_rounds=50):
        for _ in range(max_rounds):
            changed = False
            # index: for each root pair (b, c) and exponent, the roots orthogonal to both
            by_root = {}
            for (p, q, m) in self.rel:
                by_root.setdefault(p, []).append((q, m))
                by_root.setdefault(q, []).append((p, m))
            # for root a and exponent m, the set of roots b with a^* K^m b = 0
            perp = {}
            for a, lst in by_root.items():
                for b, m in lst:
                    perp.setdefault((a, m), set()).add(b)
            # R1: pair (b, c) shared by (a, m) and (d, p)
            seen = {}
            for (a, m), S in perp.items():
                for b, c in itertools.combinations(sorted(S), 2):
                    key = (b, c)
                    for (d, p) in seen.get(key, []):
                        if d == a and p == m:
                            continue
                        # a^* K^m b = a^* K^m c = 0  and  d^* K^p b = d^* K^p c = 0
                        # with b = K^ob rb etc. already folded into exponents: b, c are roots
                        if self.union(a, d, p - m):
                            changed = True
                            break
                    else:
                        seen.setdefault(key, []).append((a, m))
                        continue
                    break
                if changed:
                    break
            if not changed:
                return


class Contradiction(Exception):
    pass


def contradiction(P, edges, distinct_all=True):
    try:
        d = Deducer(P, edges, distinct_all)
        d.close()
    except Contradiction as e:
        return str(e)
    return None


if __name__ == '__main__':
    import json
    import sys
    st = json.load(open(sys.argv[1]))
    for k, C in enumerate(st['cores']):
        C = [tuple(map(tuple, e)) for e in C]
        print(k, len(C), contradiction(5, C))
