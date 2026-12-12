#!/usr/bin/env python3
"""Re-solve the final weak-model formula (weak_cegar.py) from scratch with two solvers."""
import itertools, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax')); sys.path.insert(0, HERE)
import graph_sat as GS, symbreak
from pysat.solvers import Solver
from my_resolve import orbit
st = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
ws = json.load(open(os.path.join(HERE, 'weak_cegar_state.json')))
P, B = 4, 11
cnf, pool, V, cross = GS.build(P, B, None, True, False)
def ev(u, v):
    if u > v: u, v = v, u
    return pool.id(('e', u, v))
c4_all, c4_valid = set(), set()
for quad in itertools.combinations(V, 4):
    a, b, c, d = quad
    for cyc in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
        p, q, r, s = cyc
        pairs = [(p, q), (q, r), (r, s), (s, p)]
        if all(x[0] != y[0] for x, y in pairs):
            cl = frozenset(-ev(x, y) for x, y in pairs); c4_all.add(cl)
            if p[0] == r[0] and q[0] == s[0]: c4_valid.add(cl)
cls = [list(c) for c in cnf.clauses if frozenset(c) not in c4_all or frozenset(c) in c4_valid]
cls += [[-ev(x, y) for x, y in itertools.combinations(q, 2)] for q in itertools.combinations(V, 4) if len({w[0] for w in q}) == 4]
cls += symbreak.clauses(P, ev, pool)
imgs = set()
for C in st['cores'] + [c['edges'] for c in ws['new_cores']]:
    imgs |= orbit([(tuple(u), tuple(v)) for u, v in C], P)
cls += [[-ev(*sorted(tuple(e))) for e in img] for img in imgs]
out = {'cores': len(st['cores']) + len(ws['new_cores']), 'image_clauses': len(imgs), 'clauses': len(cls)}
for name in ('glucose4', 'cadical195'):
    t = time.time()
    with Solver(name=name, bootstrap_with=cls) as s:
        out[name] = {'result': 'SAT' if s.solve() else 'UNSAT', 'seconds': round(time.time() - t, 1)}
print(json.dumps(out))
json.dump(out, open(os.path.join(HERE, 'weak_resolve.json'), 'w'), indent=1)
