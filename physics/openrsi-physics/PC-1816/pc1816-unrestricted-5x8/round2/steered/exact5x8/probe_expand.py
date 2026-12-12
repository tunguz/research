#!/usr/bin/env python3
"""Probe: does the expansion schema change satisfiability / the first candidates? (diagnostic only)"""
import sys, time
import m1util as U
from pysat.solvers import Solver
import graph_sat as GS, symbreak, cegar as CG, closure_enc as CE
P, B, E, n = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
cnf, ids, V, cross = GS.build(P, B, None, True, False)
def ev(u, v):
    u, v = CG.canon((tuple(u), tuple(v))); return ids.id(('e', u, v))
s = Solver(name='cadical195', bootstrap_with=cnf.clauses)
for c in symbreak.clauses(P, ev, ids): s.add_clause(c)
cl = CE.Enc(P, ev, ids, 3, 2, 2, distinct=True, expand=E).clauses()
print({k: len(v) for k, v in cl.items()}, flush=True)
for v in cl.values():
    for c in v: s.add_clause(c)
for it in range(n):
    t = time.time(); ok = s.solve(); print('it', it, 'SAT' if ok else 'UNSAT', f'{time.time()-t:.1f}s', flush=True)
    if not ok: break
    edges, groups = GS.decode(s.get_model(), ids, V, cross)
    S = U.canon_edges(CG.minimize(edges, groups, P))
    print('   ', len(edges), 'edges, minimized', len(S), flush=True)
    s.add_clause([-ev(u, v) for u, v in S])
