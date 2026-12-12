#!/usr/bin/env python3
"""Informative probe (not part of the claim): replace graph_sat's C4-free clauses by the part that is
valid WITHOUT the distinct-ray assumption: (i) C4s whose two diagonals are both same-setting pairs
(then p,r independent => q ~ s, impossible inside one setting), (ii) K4-free (4 pairwise orthogonal
nonzero vectors in C^3).  Keep everything else (at-most-2, hexagon, groups, coverage, counter),
symbreak lex clauses (the replaced clause family is relabelling-invariant) and the 25 certified orbits.
If SAT, test the minimised model with B1's combinatorial closure WITHOUT distinct rays."""
import itertools, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax')); sys.path.insert(0, os.path.join(ROOT, 'attack', 'exact', 'certify'))
sys.path.insert(0, HERE)
import graph_sat as GS, symbreak, cegar as CG
import exact_engine as E
from pysat.solvers import Solver
from my_resolve import orbit
st = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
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
            cl = frozenset(-ev(x, y) for x, y in pairs)
            c4_all.add(cl)
            if p[0] == r[0] and q[0] == s[0]:
                c4_valid.add(cl)
k4 = []
for quad in itertools.combinations(V, 4):
    if len({w[0] for w in quad}) == 4:
        k4.append([-ev(x, y) for x, y in itertools.combinations(quad, 2)])
base = [list(c) for c in cnf.clauses if frozenset(c) not in c4_all or frozenset(c) in c4_valid]
cls = base + k4 + symbreak.clauses(P, ev, pool)
imgs = set()
for C in st['cores']:
    imgs |= orbit([(tuple(u), tuple(v)) for u, v in C], P)
cls += [[-ev(*sorted(tuple(e))) for e in img] for img in imgs]
out = {'c4_clauses_total': len(c4_all), 'c4_kept_valid_without_distinct_rays': len(c4_valid), 'k4_clauses': len(k4)}
t = time.time()
with Solver(name='cadical195', bootstrap_with=cls) as s:
    r = s.solve()
    out['result'] = 'SAT' if r else 'UNSAT'; out['seconds'] = round(time.time() - t, 1)
    if r:
        edges, groups = GS.decode(s.get_model(), pool, V, cross)
        S = sorted({CG.canon(e) for e in CG.minimize(edges, groups, P)})
        out['groups'] = groups; out['min_edges'] = [[list(u), list(v)] for u, v in S]
        c, _ = E.certify_combinatorial(P, S, False)
        out['closure_no_distinct_contradiction'] = c is not None
        c2, _ = E.certify_combinatorial(P, S, True)
        out['closure_with_distinct_contradiction'] = c2 is not None
print(json.dumps({k: v for k, v in out.items() if k not in ('min_edges',)}))
json.dump(out, open(os.path.join(HERE, 'weak_c4_probe.json'), 'w'), indent=1)
