#!/usr/bin/env python3
"""Re-solve the archived steered-basis SAT model blocking ONLY a chosen subset of cores.

Rebuilds nonmax/graph_sat.py's model (P settings, B Bob groups, rules 1-3), adds the
lex-leader symmetry breaking of nonmax/symbreak.py (as cegar.py --lex does) and blocks
every relabelled image of the selected cores (cegar.images).  If the formula is UNSAT
with only exactly-certified cores blocked, the archived UNSAT no longer depends on any
numerically rejected core (it still depends on the model, on rules 1 and 3 assuming
distinct rays, and on the SAT solver, which emits no proof here).

usage: sat_recheck.py STATE_JSON P B [--cores certified|all|i,j,...] [--cert-tag P4]
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax'))
sys.path.insert(0, NONMAX)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('--cores', default='certified')
    ap.add_argument('--cert-tag', default='P4')
    ap.add_argument('--extra', default='', help='state JSON whose cores are also blocked (e.g. exact_cegar_X4_state.json)')
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    from cegar import images, canon
    cores = json.load(open(a.state))['cores']
    if a.cores == 'all':
        sel = list(range(len(cores)))
    elif a.cores == 'certified':
        d = os.path.join(HERE, 'certificates')
        sel = [k for k in range(len(cores)) if os.path.exists(os.path.join(d, f'{a.cert_tag}_core{k:03d}.json'))]
    else:
        sel = [int(x) for x in a.cores.split(',') if x]
    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = canon((u, v))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(a.P, ev, ids):
        solver.add_clause(c)
    nimg = 0
    extra = json.load(open(a.extra))['cores'] if a.extra else []
    for C in [cores[k] for k in sel] + extra:
        C = [tuple(map(tuple, e)) for e in C]
        for img in images(C, a.P):
            solver.add_clause([-ev(u, v) for u, v in img])
            nimg += 1
    t0 = time.time()
    ok = solver.solve()
    out = {'P': a.P, 'B': a.B, 'blocked_cores': sel, 'n_blocked': len(sel), 'extra_sets': len(extra),
           'clauses_from_cores': nimg,
           'result': 'SAT' if ok else 'UNSAT', 'seconds': round(time.time() - t0, 1)}
    if ok:
        edges, groups = GS.decode(solver.get_model(), ids, V, cross)
        out['model_edges'] = [[list(u), list(v)] for u, v in edges]
        out['model_groups'] = [[list(g) for g in grp] for grp in groups]
    print(json.dumps(out))


if __name__ == '__main__':
    main()
