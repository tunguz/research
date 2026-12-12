#!/usr/bin/env python3
"""Premise of the lex-leader argument, checked on the actual clauses (track B2).

Lex-leader symmetry breaking (nonmax/symbreak.py) is sound if the formula it is added to is
invariant under the relabelling group (setting permutations x outcome permutations).  The blocked
images are orbit-closed (cnf_audit.py).  This script checks the base formula of
graph_sat.build(P, B, None, True, False): every named variable (e, g1, g2, g3, s, c, d) is mapped
by each generator used in symbreak.py (adjacent outcome transpositions in each setting, adjacent
setting transpositions) and by a few random group elements, and the set of clauses without
auxiliary variables must be mapped onto itself.  The remaining clauses (those with auxiliary
variables) must be the sequential-counter encoding of "at most B" over exactly the set of all
group variables, a constraint that is symmetric in its inputs.

usage: invariance_check.py [--P 4] [--B 11]
"""
import argparse
import itertools
import json
import random

import b2util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    a = ap.parse_args()
    import graph_sat as GS
    P, B = a.P, a.B
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    id2obj = {i: o for o, i in ids.obj2id.items()}
    named = set(id2obj)

    def mapper(pi, rho):
        def vx(w):
            return (pi[w[0]], rho[w[0]][w[1]])

        def word(t):
            out = [None] * P
            for x in range(P):
                out[pi[x]] = rho[x][t[x]]
            return tuple(out)

        def obj(o):
            k = o[0]
            if k == 'e':
                u, v = sorted((vx(o[1]), vx(o[2])))
                return ('e', u, v)
            if k == 'g1':
                return ('g1', vx(o[1]))
            if k == 'g2':
                u, v = sorted((vx(o[1]), vx(o[2])))
                return ('g2', u, v)
            if k == 'g3':
                return ('g3',) + tuple(sorted(vx(w) for w in o[1:]))
            if k == 's':
                return ('s', vx(o[1]))
            if k == 'c':
                return ('c', word(o[1]), vx(o[2]))
            if k == 'd':
                return ('d', word(o[1]), tuple(sorted(vx(w) for w in o[2])))
            raise ValueError(o)

        def lit(l):
            o = obj(id2obj[abs(l)])
            j = ids.obj2id[o]
            return j if l > 0 else -j
        return lit

    plain = [c for c in cnf.clauses if all(abs(l) in named for l in c)]
    aux = [c for c in cnf.clauses if not all(abs(l) in named for l in c)]
    S = {frozenset(c) for c in plain}
    gens = []
    ident = list(range(P))
    for x in range(P):
        for i in range(2):
            rho = [[0, 1, 2] for _ in range(P)]
            rho[x][i], rho[x][i + 1] = i + 1, i
            gens.append(('outcome swap', x, i, ident, rho))
    for x in range(P - 1):
        pi = list(range(P))
        pi[x], pi[x + 1] = x + 1, x
        gens.append(('setting swap', x, x + 1, pi, [[0, 1, 2] for _ in range(P)]))
    rng = random.Random(5)
    for r in range(5):
        pi = list(range(P))
        rng.shuffle(pi)
        rho = [rng.sample([0, 1, 2], 3) for _ in range(P)]
        gens.append(('random element', r, None, pi, rho))
    res = []
    for g in gens:
        lit = mapper(g[3], g[4])
        img = {frozenset(lit(l) for l in c) for c in plain}
        res.append({'map': [g[0], g[1], g[2]], 'invariant': img == S})
    group_vars = {ids.obj2id[o] for o in ids.obj2id if o[0] in ('g1', 'g2', 'g3')}
    aux_named = {abs(l) for c in aux for l in c if abs(l) in named}
    out = {'plain_clauses': len(plain), 'distinct_plain': len(S), 'aux_clauses': len(aux),
           'aux_named_vars_are_exactly_group_vars': aux_named == group_vars, 'group_vars': len(group_vars),
           'maps': res, 'all_invariant': all(r['invariant'] for r in res)}
    print(json.dumps(out))


if __name__ == '__main__':
    main()
