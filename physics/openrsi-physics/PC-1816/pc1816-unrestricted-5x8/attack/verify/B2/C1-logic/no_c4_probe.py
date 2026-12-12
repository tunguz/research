#!/usr/bin/env python3
"""Verifier B2/C1-logic: how much of the 4x11 UNSAT rests on the base model's C4-free clauses?

The C4-free clauses of graph_sat (no 4-cycle p-q-r-s of cross-setting edges) are valid only if
rays of DIFFERENT settings are distinct (a C4 forces p ~ r or q ~ s).  Part 1 gives an explicit,
exactly checkable realizable configuration (Schmidt rank 3, K = I) that contains such a C4 because
two settings share a ray, so the base model is not valid without the distinct-ray assumption.
Part 2 re-solves the exact-only formula with the C4-free clauses removed (everything else as in
the claim: graph_sat clauses, symbreak lex clauses, the 25 certified orbits).
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat as GS            # noqa: E402
import symbreak                   # noqa: E402
from pysat.solvers import Solver  # noqa: E402
from my_resolve import orbit      # noqa: E402

out = {}
# ---------------- part 1: exact example (K = I, real rational vectors, unnormalised)
S = {0: [(0, 3, 4), (0, 4, -3), (1, 0, 0)],
     1: [(0, 5, 12), (0, 12, -5), (1, 0, 0)],
     2: [(1, 0, 0), (0, 1, 0), (0, 0, 1)],
     3: [(1, 0, 0), (0, 8, 15), (0, 15, -8)]}
dot = lambda a, b: sum(F(x) * F(y) for x, y in zip(a, b))
setting_ok = all(dot(S[x][i], S[x][j]) == 0 for x in S for i, j in itertools.combinations(range(3), 2))
c4 = [((0, 0), (2, 0)), ((2, 0), (1, 0)), ((1, 0), (3, 0)), ((3, 0), (0, 0))]
c4_ok = all(dot(S[u[0]][u[1]], S[v[0]][v[1]]) == 0 for u, v in c4)
out['part1'] = {'K': 'identity (maximally entangled state)', 'settings_orthogonal': setting_ok,
                'C4_edges_all_orthogonal': c4_ok, 'C4': c4,
                'note': 'vertices (2,0) and (3,0) are the same ray (1,0,0) in two different settings'}
print(out['part1'], flush=True)

# ---------------- part 2: drop the C4-free clauses
st = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
P, B = 4, 11
cnf, pool, V, cross = GS.build(P, B, None, True, False)
evars = {pool.id(('e', u, v)) for u, v in cross}


def ev(u, v):
    if u > v:
        u, v = v, u
    return pool.id(('e', u, v))


c4set = set()
for quad in itertools.combinations(V, 4):
    a, b, c, d = quad
    for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
        p, q, r, s = cyc
        pairs = [(p, q), (q, r), (r, s), (s, p)]
        if all(x[0] != y[0] for x, y in pairs):
            c4set.add(frozenset(-ev(x, y) for x, y in pairs))
base = [list(c) for c in cnf.clauses]
kept = [c for c in base if frozenset(c) not in c4set]
out['part2'] = {'base_clauses': len(base), 'c4_clauses_removed': len(base) - len(kept)}
cls = kept + symbreak.clauses(P, ev, pool)
imgs = set()
for C in st['cores']:
    imgs |= orbit([(tuple(u), tuple(v)) for u, v in C], P)
for img in imgs:
    cls.append([-ev(*sorted(tuple(e))) for e in img])
t = time.time()
with Solver(name='cadical195', bootstrap_with=cls) as sv:
    r = sv.solve()
    res = {'result': 'SAT' if r else 'UNSAT', 'seconds': round(time.time() - t, 1)}
    if r:
        edges, groups = GS.decode(sv.get_model(), pool, V, cross)
        res['model_edges'] = [[list(u), list(v)] for u, v in edges]
        res['model_groups'] = groups
        # does the model contain a C4 (i.e. is it only allowed because C4-free was dropped)?
        E = {frozenset(e) for e in edges}
        hasc4 = []
        for cl in c4set:
            es = [frozenset(next((u, v) for u, v in cross if ev(u, v) == -l)) for l in cl]
            if all(e in E for e in es):
                hasc4.append([sorted(tuple(x) for x in e) for e in es])
        res['model_C4s'] = len(hasc4)
        res['example_C4'] = hasc4[:2]
out['part2'].update(res)
print({k: v for k, v in out['part2'].items() if not k.startswith('model_e')}, flush=True)
json.dump(out, open(os.path.join(HERE, 'no_c4_probe.json'), 'w'), indent=1)
