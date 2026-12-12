#!/usr/bin/env python3
"""Is the valid 2-setting obstruction 'x0 ~ y0 and x1 perp y1, y2' implied by R1', R2, R3', Q1-Q5?
(It is valid: x0 ~ y0 makes span{x1,x2} = span{y1,y2} = W, and x1 perp W with x1 in W forces x1 = 0.)
SAT here means the listed rules do NOT imply it, i.e. the rule list is sound but not complete."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_rules import my_rules
from pysat.solvers import Solver
P = 2
rules = my_rules(P)
ids = {}
def vid(kind, u, v):
    k = (kind,) + (tuple(sorted([u, v])))
    if k not in ids:
        ids[k] = len(ids) + 1
    return ids[k]
cls = []
for fam, S in rules.items():
    for cl in S:
        cls.append([s * vid(kind, u, v) for s, kind, u, v in cl])
assume = [vid('c', (0, 0), (1, 0)), vid('e', (0, 1), (1, 1)), vid('e', (0, 1), (1, 2))]
with Solver(name='cadical195', bootstrap_with=cls) as s:
    ok = s.solve(assumptions=assume)
    model = s.get_model() if ok else None
true = sorted(k for k, i in ids.items() if model and model[i - 1] > 0) if ok else None
res = {'rule_clauses_P2': len(cls), 'core_premises_consistent_with_rules': ok, 'model_true_literals': [str(t) for t in true] if true else None}
print(json.dumps(res))
json.dump(res, open('incompleteness_check.json', 'w'), indent=1)
