#!/usr/bin/env python3
"""Probe: SAT model + lex + closure CNF, no cores.  Solve a few times (blocking each minimized
candidate as a plain clause, NOT a sound exact block: probe only) and report whether the
B1 combinatorial closure refutes each candidate.

usage: probe_closure.py P B L PM PJ [--distinct] [--n 5]
"""
import argparse
import json
import time

import m1util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('L', type=int)
    ap.add_argument('PM', type=int)
    ap.add_argument('PJ', type=int)
    ap.add_argument('--distinct', action='store_true')
    ap.add_argument('--no-perp-cross', action='store_true')
    ap.add_argument('--n', type=int, default=5)
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import exact_engine as E
    import closure_enc as CE
    t0 = time.time()
    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    lex = symbreak.clauses(a.P, ev, ids)
    enc = CE.Enc(a.P, ev, ids, a.L, a.PM, a.PJ, distinct=a.distinct, perp_cross=not a.no_perp_cross)
    cl = enc.clauses()
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    for c in lex:
        s.add_clause(c)
    n = 0
    for k, v in cl.items():
        for c in v:
            s.add_clause(c)
            n += 1
    print(f'built in {time.time()-t0:.1f}s: base {len(cnf.clauses)} lex {len(lex)} closure {n} vars {ids.top}', flush=True)
    for it in range(a.n):
        t1 = time.time()
        ok = s.solve()
        print(f'it {it}: {"SAT" if ok else "UNSAT"} in {time.time()-t1:.1f}s', flush=True)
        if not ok:
            break
        edges, groups = GS.decode(s.get_model(), ids, V, cross)
        S = U.canon_edges(CG.minimize(edges, groups, a.P))
        c0, _ = E.certify_combinatorial(a.P, S, False)
        c1, _ = E.certify_combinatorial(a.P, S, True)
        c2, _ = E.certify_combinatorial(a.P, U.canon_edges(edges), False)
        print(f'   model edges {len(edges)} groups {len(groups)} minimized {len(S)}; comb(S) {c0 is not None} '
              f'comb_distinct(S) {c1 is not None} comb(all edges) {c2 is not None}', flush=True)
        s.add_clause([-ev(u, v) for u, v in S])


if __name__ == '__main__':
    main()
