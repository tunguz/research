#!/usr/bin/env python3
"""Ablation: which closure schemas does the core-free UNSAT for P settings need?
Solves graph_sat(P,B) + lex + closure with one schema group removed at a time (diagnostic; the
formula without a schema is weaker, so SAT there means that schema group is needed).
usage: ablation.py P B [--time 120]"""
import json
import sys
import threading
import time

import sys as _s; _s.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'); import m1util as U


def main():
    P, B = int(sys.argv[1]), int(sys.argv[2])
    tl = float(sys.argv[sys.argv.index('--time') + 1]) if '--time' in sys.argv else 120.0
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import closure_enc as CE
    groups = {'perp (hdef+perp+ind)': ('hdef', 'perp', 'ind'), 'pole': ('pole',), 'trans': ('trans',),
              'chain (+chaineig)': ('chain', 'chaineig'), 'eigen (eigR+eigP)': ('eigR', 'eigP'), 'none removed': ()}
    out = {}
    for gname, drop in groups.items():
        cnf, ids, V, cross = GS.build(P, B, None, True, False)

        def ev(u, v):
            u, v = CG.canon((tuple(u), tuple(v)))
            return ids.id(('e', u, v))
        cl = [list(c) for c in cnf.clauses] + symbreak.clauses(P, ev, ids)
        for k, v in CE.Enc(P, ev, ids, 3, 2, 2, distinct=False).clauses().items():
            if k not in drop:
                cl += v
        s = Solver(name='cadical195', bootstrap_with=cl)
        t = time.time()
        timer = threading.Timer(tl, lambda: s.interrupt())
        timer.start()
        r = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        out[gname] = {True: 'SAT', False: 'UNSAT', None: f'unknown (>{tl:.0f}s)'}[r]
        print(f'{gname:24s} {out[gname]:16s} {time.time() - t:.1f}s', flush=True)
        s.delete()
    json.dump({'P': P, 'B': B, 'closure': {'L': 3, 'PM': 2, 'PJ': 2, 'distinct': False}, 'removed_group_result': out},
              open(f'/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M1/C6-logic/ablation_rerun_P{P}B{B}.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
