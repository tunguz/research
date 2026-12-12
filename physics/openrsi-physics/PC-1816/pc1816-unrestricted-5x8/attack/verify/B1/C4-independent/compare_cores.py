#!/usr/bin/env python3
"""Compare verdicts and complete fixpoint fact sets: my closure vs Astra's code.

For cores where neither finds a contradiction, both reach the least fixpoint
and the fact sets must coincide exactly (same rules, same truncation).
Also reports the counts at other power limits (informational).
"""
import json
import sys
from mpc_closure import closure, fact_set
from astra_patched import load, astra_facts

find_obstruction = load()
out = {}
for P, path in ((4, sys.argv[1]), (5, sys.argv[2])):
    cores = json.load(open(path))['cores']
    for L in (4, 2, 3, 6, 8):
        for distinct in (True, False):
            mine_flag, astra_flag, mism = [], [], []
            for i, core in enumerate(cores):
                r = closure(P, core, L=L, distinct=distinct, stop_early=True)
                assert r["complete"] or r["contradictions"]
                c, af = astra_facts(find_obstruction, P, core, L, distinct)
                if r['contradictions']:
                    mine_flag.append(i)
                if c is not None:
                    astra_flag.append(i)
                if L == 4 and c is None and not r['contradictions']:
                    if fact_set(r) != af:
                        mism.append(i)
            key = 'P%d_L%d_%s' % (P, L, 'distinct' if distinct else 'coincident')
            out[key] = {'mine': mine_flag, 'astra': astra_flag, 'agree': mine_flag == astra_flag,
                        'factset_mismatch_unflagged': mism if L == 4 else None,
                        'count': len(mine_flag), 'total': len(cores)}
            print(key, len(mine_flag), len(astra_flag), 'agree' if mine_flag == astra_flag else 'DISAGREE',
                  ('factset mismatches %s' % mism) if L == 4 else '', flush=True)
json.dump(out, open('compare_cores.json', 'w'), indent=1)
