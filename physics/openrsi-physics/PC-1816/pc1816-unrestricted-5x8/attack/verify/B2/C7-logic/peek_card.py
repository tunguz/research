#!/usr/bin/env python3
"""Peek at the structure of pysat's seqcounter clauses inside graph_sat.build(4, 11, None, True, False)."""
import sys, collections
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax')
import graph_sat as GS
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

cnf, ids, V, cross = GS.build(4, 11, None, True, False)
named = set(ids.obj2id.values())
aux = [c for c in cnf.clauses if not all(abs(l) in named for l in c)]
auxvars = sorted({abs(l) for c in aux for l in c if abs(l) not in named})
print('total vars', ids.top, 'named', len(named), 'aux clauses', len(aux), 'aux vars', len(auxvars), 'range', auxvars[0], auxvars[-1])
print('length histogram', collections.Counter(len(c) for c in aux))
# small instance to understand the pattern
for n, k in [(6, 2), (7, 3)]:
    enc = CardEnc.atmost(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter)
    print(f'n={n} k={k} nv={enc.nv} nclauses={len(enc.clauses)}')
    for c in enc.clauses:
        print('   ', c)
