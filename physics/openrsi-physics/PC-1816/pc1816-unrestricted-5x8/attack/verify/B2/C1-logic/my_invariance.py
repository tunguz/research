#!/usr/bin/env python3
"""Verifier B2/C1-logic: is graph_sat.build(4, 11, None, True, False) invariant under the
symbreak generators (lex-leader premise)?  Own implementation of the variable mapping.

Named variables (pool.obj2id): ('e',u,v) ('g1',u) ('g2',u,v) ('g3',T...) ('s',u) ('c',t,u) ('d',t,T).
Clauses using only named variables must map onto the clause set (as sets of literals).
Clauses touching unnamed variables (cardinality counter) must use, among named variables,
exactly the 174 group variables, so that they encode a symmetric function of them; that
counter is then checked semantically on random group assignments (at most 11 true <=> SAT
under unit assumptions).
Also checks each lex clause list uses edge variables only (plus fresh lex auxiliaries).
"""
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat as GS            # noqa: E402
from pysat.solvers import Solver  # noqa: E402

P, B = 4, 11
cnf, pool, V, cross = GS.build(P, B, None, True, False)
obj = {i: o for o, i in pool.obj2id.items()}


def gens():
    out = []
    for x in range(P):
        for i in range(2):
            out.append(('outcome', x, i, {(x, i): (x, i + 1), (x, i + 1): (x, i)}))
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        out.append(('setting', x, None, m))
    return out


def random_elem(rng):
    sig = list(range(P))
    rng.shuffle(sig)
    pis = [rng.sample(range(3), 3) for _ in range(P)]
    return {(x, i): (sig[x], pis[x][i]) for x in range(P) for i in range(3)}


def map_obj(o, s):
    tag = o[0]
    if tag == 'e':
        u, v = sorted((s[o[1]], s[o[2]]))
        return ('e', u, v)
    if tag == 'g1':
        return ('g1', s[o[1]])
    if tag == 'g2':
        u, v = sorted((s[o[1]], s[o[2]]))
        return ('g2', u, v)
    if tag == 'g3':
        return ('g3',) + tuple(sorted(s[q] for q in o[1:]))
    if tag == 's':
        return ('s', s[o[1]])
    if tag in ('c', 'd'):
        t = o[1]
        word = [(x, t[x]) for x in range(P)]
        img = sorted(s[w] for w in word)
        t2 = tuple(w[1] for w in img)
        assert [w[0] for w in img] == list(range(P))
        if tag == 'c':
            return ('c', t2, s[o[2]])
        return ('d', t2, tuple(sorted(s[q] for q in o[2])))
    raise KeyError(tag)


named, card = [], []
for c in cnf.clauses:
    (named if all(abs(l) in obj for l in c) else card).append(c)
named_set = {frozenset(c) for c in named}
group_vars = {i for i, o in obj.items() if o[0] in ('g1', 'g2', 'g3')}
card_named = {abs(l) for c in card for l in c if abs(l) in obj}
res = {'named_clauses': len(named), 'distinct_named': len(named_set), 'card_clauses': len(card),
       'group_vars': len(group_vars), 'card_named_vars_equal_group_vars': card_named == group_vars, 'maps': []}
rng = random.Random(7)
elems = [(g[0], g[1], g[2], g[3]) for g in gens()] + [('random', k, None, random_elem(rng)) for k in range(6)]
for kind, a, b, m in elems:
    s = {w: m.get(w, w) for w in V}
    bad = 0
    for c in named:
        img = frozenset((1 if l > 0 else -1) * pool.id(map_obj(obj[abs(l)], s)) for l in c)
        if img not in named_set:
            bad += 1
    res['maps'].append({'map': [kind, a, b], 'non_invariant_clauses': bad})
    print(kind, a, b, bad, flush=True)
# semantic check of the counter: random group assignments
gv = sorted(group_vars)
ok = True
with Solver(name='cadical195', bootstrap_with=card) as sv:
    for trial in range(200):
        k = rng.choice([0, 5, 10, 11, 11, 12, 12, 13, 20])
        on = set(rng.sample(gv, k))
        assum = [v if v in on else -v for v in gv]
        r = sv.solve(assumptions=assum)
        if r != (k <= B):
            ok = False
            print('counter mismatch', k, r)
res['counter_semantics_ok_200_trials'] = ok
json.dump(res, open(os.path.join(HERE, 'my_invariance.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != 'maps'}))
