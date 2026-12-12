#!/usr/bin/env python3
"""Profile the certification pipeline on the k-th SAT candidate (diagnostic only, single process)."""
import json
import sys
import time

import m1util as U
import exact_loop as EL


def main():
    P, B, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import closure_enc as CE
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))
    for c in symbreak.clauses(P, ev, ids):
        s.add_clause(c)
    for v in CE.Enc(P, ev, ids, 3, 2, 2, distinct=True).clauses().values():
        for c in v:
            s.add_clause(c)
    for it in range(k + 1):
        assert s.solve()
        edges, groups = GS.decode(s.get_model(), ids, V, cross)
        S = U.canon_edges(CG.minimize(edges, groups, P))
        s.add_clause([-ev(u, v) for u, v in S])
    print('candidate', len(S), 'edges', S, flush=True)
    EL.winit(P, U.SMAX_NUM, {'starts': 12, 'budget': 60, 'budget2': 45, 'lp_time': 40, 'max_D': 8, 'pf_max_D': 10,
                             'alt_cores': 1, 'filter_cap': 200, 'filter_budget': 20, 'allow_distinct': True})
    t = time.time()
    ok, c, z, Pc, parts = EL.w_numtest(S, 24, seed0=50_000)
    print(f'numtest: ok {ok} res2 {c:.2e} {time.time()-t:.1f}s', flush=True)
    t = time.time()
    Cn = EL.w_numcore(S, 12)
    print(f'numcore: {len(Cn)} edges {time.time()-t:.1f}s {Cn}', flush=True)
    import exact_engine as E
    t = time.time()
    cert = E.certify(P, Cn, allow_distinct=True, max_D=8, budget=60, time_limit=40, pf_max_D=10, verbose=True)
    print(f'certify(numcore): {None if cert is None else cert["method"]} {time.time()-t:.1f}s', flush=True)


if __name__ == '__main__':
    main()
