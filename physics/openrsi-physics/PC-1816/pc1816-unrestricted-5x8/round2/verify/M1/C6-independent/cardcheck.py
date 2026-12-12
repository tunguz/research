#!/usr/bin/env python3
"""Sampled check that the unnamed-variable clauses of P4B11_M1 encode at-most-11 over the 174 Bob-group variables."""
import gzip, json, random, sys
from pysat.solvers import Solver
pre = sys.argv[1]; out = sys.argv[2]
tup = lambda x: tuple(tup(y) for y in x) if isinstance(x, list) else x
name = {int(k): tup(v) for k, v in json.load(gzip.open(pre + '.varmap.json.gz', 'rt')).items()}
card = []
with gzip.open(pre + '.cnf.gz', 'rt') as f:
    for line in f:
        if line[0] in 'cp':
            continue
        lits = [int(t) for t in line.split()[:-1]]
        if any(abs(l) not in name for l in lits):
            card.append(lits)
grp = sorted({abs(l) for c in card for l in c if abs(l) in name})
allgrp = sorted(v for v, n in name.items() if n[0] in ('g1', 'g2', 'g3'))
rng = random.Random(1)
res = {'card_clauses': len(card), 'group_vars_in_card': len(grp), 'group_vars_total': len(allgrp),
       'same_set': grp == allgrp, 'samples': {}}
ok = True
with Solver(name='minisat22', bootstrap_with=card) as S:
    for k in list(range(0, 16)) + [20, 40, 174]:
        n_sat = 0; trials = 60 if k < 174 else 1
        for _ in range(trials):
            on = set(rng.sample(allgrp, k))
            n_sat += S.solve(assumptions=[v if v in on else -v for v in allgrp])
        res['samples'][k] = f'{n_sat}/{trials} SAT'
        if (k <= 11 and n_sat != trials) or (k > 11 and n_sat != 0):
            ok = False
res['at_most_11_consistent_on_samples'] = ok
json.dump(res, open(out, 'w'), indent=1); print(json.dumps(res))
