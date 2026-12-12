#!/usr/bin/env python3
"""Steered-basis model WITHOUT the distinct-ray assumption (track M1).

Same as nonmax/graph_sat.py build(P, B, E, tri_extra=True, symbreak=False) except:
  * rule 1 (C4-free) and rule 3 (no hexagon), which assume pairwise distinct rays, are dropped;
    rule 1 is replaced by its coincidence-aware form (C4'): for a 4-cycle p-q-r-s-p of cross edges,
        -e(pq) | -e(qr) | -e(rs) | -e(sp) | P(p,r,0) | P(q,s,0)
    (p and r are both orthogonal to q and s; if q, s are not parallel the perpendicular line is
    unique, so p ~ r; otherwise q ~ s).  P(a,b,0) is the closure variable "a ~ b" (closure_enc.py).
  * rule 2 (at most two neighbours in one setting) is kept: it holds for any nonzero vector.
  * coverage counts the extra exclusions that coincident rays give: a steered-basis Bob setting
    built on a served vertex v excludes every word that contains a vertex u ~ v together with a
    G-neighbour of u (T1(v) = T1(u) as bases; T2/T3 likewise, since nb(v) = nb(u)).  The literal
    c(t,u) "word t is excluded through u" now requires  sc(u)  instead of served(u), where
        sc(u) -> served(u) | OR_v z(u,v),   z(u,v) -> served(v),   z(u,v) -> P(u,v,0).
    T3 extras (d variables) are unchanged.
Nothing else changes; the closure CNF must be used WITHOUT the distinct-ray schemas.
"""
import itertools

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool


def build(P=4, B=11, E=None, tri_extra=True):
    V = [(x, i) for x in range(P) for i in range(3)]
    pool = IDPool()
    cnf = CNF()

    def e(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))

    def P0(a, b):
        if a > b:
            a, b = b, a
        return pool.id(('P', a, b, 0))

    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    evars = [e(u, v) for u, v in cross]
    # (C4') coincidence-aware C4 rule
    for quad in itertools.combinations(V, 4):
        a, b, c, d = quad
        for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            p, q, r, s = cyc
            pairs = [(p, q), (q, r), (r, s), (s, p)]
            if all(x[0] != y[0] for x, y in pairs):
                cnf.append([-e(x, y) for x, y in pairs] + [P0(p, r), P0(q, s)])
    # rule 2: at most 2 neighbours in another part
    for u in V:
        for x in range(P):
            if x == u[0]:
                continue
            cnf.append([-e(u, (x, i)) for i in range(3)])

    g1 = {u: pool.id(('g1', u)) for u in V}
    g2 = {}
    for u, v in cross:
        g2[(u, v)] = pool.id(('g2', u, v))
        cnf.append([-g2[(u, v)], e(u, v)])
    g3 = {}
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) < 3:
            continue
        g3[T] = pool.id(('g3',) + T)
        for u, v in itertools.combinations(T, 2):
            cnf.append([-g3[T], e(u, v)])
    served = {u: pool.id(('s', u)) for u in V}
    for u in V:
        groups = [g1[u]] + [g2[k] for k in g2 if u in k] + [g3[k] for k in g3 if u in k]
        cnf.append([-served[u]] + groups)
        for gvar in groups:
            cnf.append([-gvar, served[u]])
    # served up to coincidence
    sc = {u: pool.id(('sc', u)) for u in V}
    for u in V:
        zs = []
        for v in V:
            if v == u or v[0] == u[0]:
                continue
            z = pool.id(('z', u, v))
            zs.append(z)
            cnf.append([-z, served[v]])
            cnf.append([-z, P0(u, v)])
        cnf.append([-sc[u], served[u]] + zs)
    allgroups = list(g1.values()) + list(g2.values()) + list(g3.values())
    card = CardEnc.atmost(lits=allgroups, bound=B, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    if E is not None:
        card = CardEnc.atmost(lits=evars, bound=E, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(card.clauses)

    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        lits = []
        for u in word:
            c = pool.id(('c', t, u))
            lits.append(c)
            cnf.append([-c, sc[u]])
            cnf.append([-c] + [e(u, w) for w in word if w != u])
        if tri_extra:
            wset = set(word)
            for T, gv in g3.items():
                if wset & set(T):
                    continue
                d = pool.id(('d', t, T))
                lits.append(d)
                cnf.append([-d, gv])
                for q in T:
                    cnf.append([-d] + [e(q, w) for w in word if w[0] != q[0]])
        cnf.append(lits)
    return cnf, pool, V, cross
