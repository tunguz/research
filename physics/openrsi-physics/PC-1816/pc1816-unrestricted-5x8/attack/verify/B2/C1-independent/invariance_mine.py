#!/usr/bin/env python3
"""Lex-leader premise for MY encoding: every clause except the cardinality encoding (whose semantics,
'at most B of the 174 group variables', is permutation-invariant) is mapped onto the clause set
itself by every relabelling used (generators + random group elements), with variables permuted
through their keys.  Built with all 25 cores and no lex clauses.
"""
import json
import random
import sys

import my_cnf as M


def main():
    out = sys.argv[1]
    P = 4
    cores = [[tuple(map(tuple, e)) for e in C] for C in json.load(open(sys.argv[2]))['cores']]
    clauses, pool, info, cross, groups = M.build(P, 11, cores, 'none')
    id2obj = pool.id2obj
    keyed = set(id2obj.keys())
    noncard = [c for c in clauses if all(abs(l) in keyed for l in c)]
    card = len(clauses) - len(noncard)
    card_vars_in_noncard = 0
    S0 = {tuple(sorted(c)) for c in noncard}

    def make_map(sig):
        def word(t):
            tt = [None] * P
            for x in range(P):
                y, j = sig[(x, t[x])]
                tt[y] = j
            return tuple(tt)

        def mp(key):
            tag = key[0]
            if tag == 'E':
                a, b = sorted((sig[key[1]], sig[key[2]]))
                return ('E', a, b)
            if tag == 'T1':
                return ('T1', sig[key[1]])
            if tag == 'T2':
                a, b = sorted((sig[key[1]], sig[key[2]]))
                return ('T2', a, b)
            if tag == 'T3':
                return ('T3',) + tuple(sorted(sig[q] for q in key[1:]))
            if tag == 'S':
                return ('S', sig[key[1]])
            if tag == 'R':
                return ('R', word(key[1]), sig[key[2]])
            if tag == 'R3':
                return ('R3', word(key[1]), tuple(sorted(sig[q] for q in key[2])))
            raise KeyError(key)
        return mp

    rng = random.Random(5)
    elems = []
    for x in range(P):
        for (i, j) in ((0, 1), (1, 2), (0, 2)):
            m = {(y, k): (y, k) for y in range(P) for k in range(3)}
            m[(x, i)], m[(x, j)] = (x, j), (x, i)
            elems.append(('outcome', x, i, j, m))
    for x in range(P):
        for y in range(x + 1, P):
            m = {(z, k): (z, k) for z in range(P) for k in range(3)}
            for k in range(3):
                m[(x, k)], m[(y, k)] = (y, k), (x, k)
            elems.append(('setting', x, y, None, m))
    for r in range(20):
        sp = list(range(P))
        rng.shuffle(sp)
        ops = [rng.sample(range(3), 3) for _ in range(P)]
        elems.append(('random', r, None, None, {(x, i): (sp[x], ops[x][i]) for x in range(P) for i in range(3)}))
    res = []
    allok = True
    for name, p1, p2, p3, sig in elems:
        mp = make_map(sig)
        S1 = set()
        for c in noncard:
            S1.add(tuple(sorted((1 if l > 0 else -1) * pool.id(mp(id2obj[abs(l)])) for l in c)))
        ok = S1 == S0 and pool.top == info['vars']
        allok &= ok
        res.append({'elem': [name, p1, p2, p3], 'invariant': ok})
    # group variables are permuted among themselves (cardinality semantics invariant)
    gv = {g for g, _, _ in groups}
    gok = True
    for name, p1, p2, p3, sig in elems:
        mp = make_map(sig)
        if {pool.id(mp(id2obj[g])) for g in gv} != gv:
            gok = False
    summ = {'noncard_clauses': len(noncard), 'card_clauses': card, 'elements_tested': len(elems),
            'all_invariant': allok, 'group_vars_permuted': gok}
    print(summ)
    json.dump({'summary': summ, 'per_element': res}, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
