#!/usr/bin/env python3
"""Is the DRAT-checked CNF (cegar4x11/proof/P4B11_B2.cnf.gz) the same clause set as my own rebuild?"""
import gzip, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from my_resolve import build
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
st = json.load(open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'state_fresh.json')))
cls, pool, V, cross, nb, nl, ni = build(4, 11, st['cores'])
mine = {frozenset(c) for c in cls}
theirs = []
hdr = None
with gzip.open(os.path.join(ROOT, 'attack', 'exact', 'cegar4x11', 'proof', 'P4B11_B2.cnf.gz'), 'rt') as f:
    for l in f:
        if l.startswith('c'):
            continue
        if l.startswith('p'):
            hdr = l.split()
            continue
        xs = [int(x) for x in l.split()]
        assert xs[-1] == 0
        theirs.append(frozenset(xs[:-1]))
ts = set(theirs)
print(json.dumps({'header': hdr, 'their_clauses': len(theirs), 'their_distinct': len(ts), 'my_clauses': len(cls),
                  'my_distinct': len(mine), 'equal_as_sets': ts == mine, 'only_theirs': len(ts - mine),
                  'only_mine': len(mine - ts), 'max_var_mine': pool.top}))
