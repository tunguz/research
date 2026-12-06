#!/usr/bin/env python3
"""Combinatorial search in the steering picture for a general two-qutrit state.

Steering picture.  For a pure state with Schmidt matrix Lambda (G = Lambda^2),
Alice's outcome (x, a) steers Bob to alpha = Lambda conj(phi_{x,a}).  Bob's
rank-one effects are vectors beta with sum beta beta^* = I, and an outcome pair
has probability zero iff <beta, alpha> = 0.  The steered states of one Alice
setting are G^{-1}-orthonormal, so for G != I they are NOT mutually orthogonal,
and steered states of different settings may be orthogonal ("G-adjacent":
phi^* G phi' = 0).

Bob bases built from steered states (all vectors Hermitian-orthonormal):
  T1(u)      = {u, two vectors spanning u^perp}           excludes words that contain u and a neighbour of u
  T2(u,v)    = {u, v, perp(u,v)} for adjacent u, v         = T1(u) union T1(v)
  T3(u,v,w)  = {u, v, w} for a triangle                    excludes words in which each of u, v, w has a neighbour
So with these Bob settings an Alice word is excluded iff it contains an edge
of the G-adjacency graph incident to a served vertex (plus the T3 extras).

Necessary conditions on the G-adjacency graph used here (all hold for any G):
  * C4-free: two distinct rays of C^3 have exactly one common perpendicular;
  * a vertex has at most 2 neighbours in another setting (3 would span C^3);
  * no hexagon between two settings (a 3x3 matrix U'^* G U with exactly the
    permutation entries nonzero forces U to be an eigenbasis of G and U' = U).
Realizability is checked separately (realize.py).
"""
import argparse
import itertools
import json
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def build(P=5, B=8, E=None, tri_extra=True, symbreak=True):
    V = [(x, i) for x in range(P) for i in range(3)]
    pool = IDPool()
    cnf = CNF()

    def e(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))

    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    evars = [e(u, v) for u, v in cross]
    adj = {u: [w for w in V if w[0] != u[0]] for u in V}

    # C4-free: for 4 distinct vertices, each of the 3 cyclic orders
    for quad in itertools.combinations(V, 4):
        a, b, c, d = quad
        for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            p, q, r, s = cyc
            pairs = [(p, q), (q, r), (r, s), (s, p)]
            if all(x[0] != y[0] for x, y in pairs):
                cnf.append([-e(x, y) for x, y in pairs])
    # at most 2 neighbours in another part
    for u in V:
        for x in range(P):
            if x == u[0]:
                continue
            cnf.append([-e(u, (x, i)) for i in range(3)])
    # no hexagon between two parts
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            cnf.append([-e((x, i), (y, j)) for i in range(3) for j in range(3) if j != perm[i]])

    # Bob bases (groups)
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
    allgroups = list(g1.values()) + list(g2.values()) + list(g3.values())
    card = CardEnc.atmost(lits=allgroups, bound=B, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    if E is not None:
        card = CardEnc.atmost(lits=evars, bound=E, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(card.clauses)

    # coverage of every Alice word (transversal)
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        lits = []
        for u in word:
            c = pool.id(('c', t, u))
            lits.append(c)
            cnf.append([-c, served[u]])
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

    if symbreak:
        # vertex 0 of part 0 is served (some vertex is served; relabel)
        cnf.append([served[(0, 0)]])
    return cnf, pool, V, cross


def decode(model, pool, V, cross):
    ms = set(l for l in model if l > 0)
    edges = [(u, v) for u, v in cross if pool.id(('e', min(u, v), max(u, v))) in ms]
    groups = []
    for u in V:
        if pool.id(('g1', u)) in ms:
            groups.append([u])
    for u, v in cross:
        if pool.id(('g2', u, v)) in ms:
            groups.append([u, v])
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3 and pool.id(('g3',) + T) in ms:
            groups.append(list(T))
    return edges, groups


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--E', type=int, default=None)
    ap.add_argument('--no-tri-extra', action='store_true')
    ap.add_argument('--count', type=int, default=1)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    t0 = time.time()
    cnf, pool, V, cross = build(a.P, a.B, a.E, not a.no_tri_extra)
    print(f'P={a.P} B={a.B} E<={a.E} vars={pool.top} clauses={len(cnf.clauses)} build {time.time()-t0:.1f}s', flush=True)
    sols = []
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        while len(sols) < a.count:
            t1 = time.time()
            ok = s.solve()
            print('SAT' if ok else 'UNSAT', f'{time.time()-t1:.1f}s', flush=True)
            if not ok:
                break
            edges, groups = decode(s.get_model(), pool, V, cross)
            sols.append({'edges': edges, 'groups': groups})
            print(f'  edges={len(edges)} groups={groups}')
            s.add_clause([-pool.id(('e', min(u, v), max(u, v))) for u, v in edges])
    if a.out:
        json.dump(sols, open(a.out, 'w'))


if __name__ == '__main__':
    main()
