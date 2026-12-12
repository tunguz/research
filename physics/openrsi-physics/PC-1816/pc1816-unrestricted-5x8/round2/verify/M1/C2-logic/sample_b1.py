#!/usr/bin/env python3
"""Sample SAT models of graph_sat(P,B) + lex + closure CNF (track M1's default L=3, PM=2, PJ=2, distinct rays),
blocking each minimized cover by a plain clause (sampling only, not a sound block), and test each cover graph with
(a) B1's combinatorial closure (power limit 4, distinct rays) and (b) B1 closure + expansion case split
(expansion_refute.refute, setting and triangle expansions, no distinct rays).  Writes sample_b1_P{P}B{B}.json."""
import json, os, sys, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))
ROOT = os.path.abspath(os.path.join(TRACK, '..', '..', '..'))
for p in (os.path.join(ROOT, 'attack', 'exact', 'certify'), os.path.join(ROOT, 'nonmax'), TRACK, HERE):
    if p not in sys.path:
        sys.path.insert(0, p)
from pysat.solvers import Solver
import graph_sat as GS, symbreak, cegar as CG, closure_enc as CE, exact_engine as E
import expansion_refute as XR
P, B, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
cnf, ids, V, cross = GS.build(P, B, None, True, False)
def ev(u, v):
    u, v = CG.canon((tuple(u), tuple(v))); return ids.id(('e', u, v))
clauses = [list(c) for c in cnf.clauses] + symbreak.clauses(P, ev, ids)
for v in CE.Enc(P, ev, ids, 3, 2, 2, distinct=True).clauses().values():
    clauses += v
s = Solver(name='cadical195', bootstrap_with=clauses)
res = []
t0 = time.time()
for it in range(N):
    if not s.solve():
        res.append({'result': 'UNSAT'}); break
    edges, groups = GS.decode(s.get_model(), ids, V, cross)
    S = sorted({CG.canon((tuple(u), tuple(v))) for u, v in CG.minimize(edges, groups, P)})
    b1d = E.certify_combinatorial(P, S, True)[0]
    b1n = E.certify_combinatorial(P, S, False)[0]
    st = {'leaves': 0, 'open': 0}
    tree = XR.refute(P, S, False, 4, [], True, True, stats=st, maxdepth=8)
    r = {'it': it, 'n_edges': len(S), 'b1_distinct': None if b1d is None else b1d['contradiction']['rule'],
         'b1_nodistinct': None if b1n is None else b1n['contradiction']['rule'],
         'expansion_refuted_nodistinct': XR.all_closed(tree), 'expansion_stats': st,
         'cover_edges': [[list(u), list(v)] for u, v in S], 'groups': [[list(u) for u in g] for g in groups]}
    res.append(r)
    print(json.dumps({k: v for k, v in r.items() if k not in ('cover_edges', 'groups')}), flush=True)
    s.add_clause([-ev(u, v) for u, v in S])
    json.dump(res, open(os.path.join(HERE, f'sample_b1_P{P}B{B}.json'), 'w'), indent=1)
print('total', round(time.time() - t0, 1), 's')
