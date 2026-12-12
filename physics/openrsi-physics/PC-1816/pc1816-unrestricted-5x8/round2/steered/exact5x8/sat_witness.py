#!/usr/bin/env python3
"""Closure-consistent covers: a satisfying assignment of  graph_sat(P,B) + lex + closure CNF.

Solves the formula, re-evaluates every clause on the returned model (independent of the solver), and
checks the decoded candidate with B1's combinatorial closure (exact_engine.certify_combinatorial, power
limit 4, with and without the distinct-ray assumption) on both the minimized cover and the full model
graph.  Records edges, groups and the closure verdicts in sat_witness_P{P}B{B}.json.

usage: sat_witness.py P B [--distinct] [--L 3 --PM 2 --PJ 2] [--n 3]
"""
import argparse
import json
import os
import time

import m1util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('--distinct', action='store_true')
    ap.add_argument('--L', type=int, default=3)
    ap.add_argument('--PM', type=int, default=2)
    ap.add_argument('--PJ', type=int, default=2)
    ap.add_argument('--n', type=int, default=3)
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import closure_enc as CE
    import exact_engine as E
    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))
    clauses = [list(c) for c in cnf.clauses] + symbreak.clauses(a.P, ev, ids)
    for v in CE.Enc(a.P, ev, ids, a.L, a.PM, a.PJ, distinct=a.distinct).clauses().values():
        clauses += v
    s = Solver(name='cadical195', bootstrap_with=clauses)
    out = {'P': a.P, 'B': a.B, 'closure': {'L': a.L, 'PM': a.PM, 'PJ': a.PJ, 'distinct': a.distinct},
           'clauses': len(clauses), 'witnesses': []}
    for it in range(a.n):
        t = time.time()
        ok = s.solve()
        if not ok:
            out['witnesses'].append({'result': 'UNSAT after previous witnesses blocked'})
            break
        model = s.get_model()
        val = set(l for l in model)
        viol = sum(1 for c in clauses if not any(l in val for l in c))
        edges, groups = GS.decode(model, ids, V, cross)
        full = U.canon_edges(edges)
        S = U.canon_edges(CG.minimize(edges, groups, a.P))
        assert CG.covers(S, groups, a.P)
        rec = {'seconds': round(time.time() - t, 1), 'clauses_violated_by_model': viol, 'groups': groups,
               'model_edges': U.edges_json(full), 'cover_edges': U.edges_json(S),
               'B1_closure_contradiction': {
                   'cover_no_distinct': E.certify_combinatorial(a.P, S, False)[0] is not None,
                   'cover_distinct': E.certify_combinatorial(a.P, S, True)[0] is not None,
                   'model_graph_no_distinct': E.certify_combinatorial(a.P, full, False)[0] is not None,
                   'model_graph_distinct': E.certify_combinatorial(a.P, full, True)[0] is not None}}
        out['witnesses'].append(rec)
        print(json.dumps({k: v for k, v in rec.items() if 'edges' not in k}), flush=True)
        s.add_clause([-ev(u, v) for u, v in S])
    fn = os.path.join(U.HERE, f'sat_witness_P{a.P}B{a.B}{"_d" if a.distinct else ""}.json')
    json.dump(out, open(fn, 'w'), indent=1)
    print('wrote', fn)


if __name__ == '__main__':
    main()
