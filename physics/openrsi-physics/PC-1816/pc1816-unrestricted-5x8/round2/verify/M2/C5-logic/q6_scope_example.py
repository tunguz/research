#!/usr/bin/env python3
"""Hand-built illustration of the scope of claim C5: the proof CNF (cmodel.build, no Q6) is complete
w.r.t. cmodel.Config only on Q6-consistent assignments.
Assignment (P=4): settings 0 and 1 are the same basis (c((0,i),(1,i)), i = 0,1,2; Q5-consistent),
e((0,0),(1,1)) = 1 but e((1,0),(0,1)) = 0 (violates Q6, satisfies R1', R2, R3', Q1-Q5).
Group T1((1,0)) and word t = (1, 0, 0, 0): Config says excluded (class {(0,0),(1,0)} is recorded
orthogonal to class {(0,1),(1,1)}); the CNF (word selector for t only) is UNSAT.
Geometrically impossible (Q6 is valid), so harmless for UNSAT proofs; it shows Q6 consistency is a
necessary part of the stated scope.
"""
import itertools
import json
import sys

COINC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, COINC)
import cmodel as M  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

P = 4
clauses, pool, info = M.build(P, 1, coinc=True, card=False, word_selectors=True)
rclauses, rpool, rinfo = M.build(P, 1, coinc=True, card=False, q6=True)
cross = info['cross']
E = {M.vk((0, 0), (1, 1))}
C = {M.vk((0, i), (1, i)) for i in range(3)}
fixed = [pool.id(('e',) + p) * (1 if p in E else -1) for p in cross]
fixed += [pool.id(('c',) + p) * (1 if p in C else -1) for p in cross]
res = {}
for name, tags in (('R1-R3,Q1-Q5', ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')),
                   ('Q6', ('Q6',))):
    rules = [c for c, t in zip(rclauses, rinfo['tags']) if t in tags]
    with Solver(name='cadical195', bootstrap_with=rules) as s:
        res['satisfies_' + name] = s.solve(assumptions=fixed)
g = ((1, 0),)
gvars = {(u,): v for u, v in info['g1'].items()}
gvars.update({tuple(k): v for k, v in info['g2'].items()})
gvars.update({tuple(k): v for k, v in info['g3'].items()})
t = (1, 0, 0, 0)
word = [(x, t[x]) for x in range(P)]
cfg = M.Config(P, sorted(E), sorted(C))
res['config_excluded'] = cfg.excluded(word, list(g))
with Solver(name='cadical195', bootstrap_with=clauses) as s:
    res['cnf_excluded'] = s.solve(assumptions=fixed + [gvars[h] if h == g else -gvars[h] for h in gvars]
                                  + [pool.id(('req', t))])
print(json.dumps(res))
