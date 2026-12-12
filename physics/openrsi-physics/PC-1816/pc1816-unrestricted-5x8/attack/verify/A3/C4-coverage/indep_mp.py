#!/usr/bin/env python3
"""Independent re-implementation of the metric-power closure (written for the C4 audit; it does
not import Astra's code).

Vectors: one nonzero vector per Alice outcome (x, i) in C^3 (the steered vectors), K Hermitian
positive definite (any such K; the model has K = G^-1 diagonal).
Facts:
    O(a, b, m) : a^* K^m b = 0                  (symmetric in a, b)
    Q(a, b, k) : a = c K^k b for some c != 0     (Q(b, a, -k) equivalently)
Initial: O(a, b, 1) for a != b in one setting (K-orthogonality of a steered basis);
         O(a, b, 0) for every input edge; Q(a, a, 0).
Sound rules (any PD Hermitian K, coincident rays allowed):
    contradiction : O(a, b, m) and Q(a, b, k)  ->  b^* K^(m+k) b = 0, impossible;
    transport     : Q(a, b, k), O(b, c, q) -> O(a, c, q - k);  Q(a, b, k), Q(b, c, j) -> Q(a, c, k + j);
    perpendicular : b != c with some O(b, c, s) (so b and K^r c are independent for EVERY r);
                    O(a, b, m), O(a, c, m + r), O(d, b, p), O(d, c, p + r) -> Q(a, d, p - m)
                    (K^m a and K^p d both lie in the 1-dim complement of span(b, K^r c)).
    distinct=True adds: Q(a, b, 0) with a != b is a contradiction, and the perpendicular rule
                    with r = 0 also for pairs b != c without an O(b, c, .) fact (distinct rays).
All facts are kept only with |power| <= L.  Computed as a least fixpoint by naive iteration.
"""
from itertools import combinations, product


def contradiction(P, edges, L, distinct=False):
    V = [(x, i) for x in range(P) for i in range(3)]
    O = {}
    Q = {}

    def addO(a, b, m):
        if abs(m) > L:
            return False
        s = O.setdefault((a, b), set())
        if m in s:
            return False
        s.add(m)
        O.setdefault((b, a), set()).add(m)
        return True

    def addQ(a, b, k):
        if abs(k) > L:
            return False
        s = Q.setdefault((a, b), set())
        if k in s:
            return False
        s.add(k)
        Q.setdefault((b, a), set()).add(-k)
        return True

    for a in V:
        addQ(a, a, 0)
    for x in range(P):
        for i, j in combinations(range(3), 2):
            addO((x, i), (x, j), 1)
    for u, v in edges:
        addO(tuple(u), tuple(v), 0)

    changed = True
    while changed:
        # contradiction test on the current facts
        for (a, b), ks in Q.items():
            if O.get((a, b)):
                return True
            if distinct and a != b and 0 in ks:
                return True
        changed = False
        # transport
        for (a, b), ks in list(Q.items()):
            for k in list(ks):
                if a == b and k == 0:
                    continue
                for c in V:
                    for q in list(O.get((b, c), ())):
                        changed |= addO(a, c, q - k)
                    for j in list(Q.get((b, c), ())):
                        changed |= addQ(a, c, k + j)
        # perpendicular
        for b, c in combinations(V, 2):
            indep_all = bool(O.get((b, c)))
            if not indep_all and not distinct:
                continue
            groups = {}
            for a in V:
                for m in O.get((a, b), ()):
                    for n in O.get((a, c), ()):
                        r = n - m
                        if not indep_all and r != 0:
                            continue
                        groups.setdefault(r, []).append((a, m))
            for hits in groups.values():
                for (a, m), (d, p) in combinations(hits, 2):
                    changed |= addQ(a, d, p - m)
    # final state is a fixpoint; test once more
    for (a, b), ks in Q.items():
        if O.get((a, b)):
            return True
        if distinct and a != b and 0 in ks:
            return True
    return False
