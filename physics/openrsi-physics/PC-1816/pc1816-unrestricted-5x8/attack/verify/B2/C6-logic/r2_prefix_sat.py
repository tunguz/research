#!/usr/bin/env python3
"""C6 (round 2): non-vacuity sanity check.  The shared base+lex prefix (graph_sat model + symbreak
clauses, no blocking clauses) must be satisfiable; otherwise both UNSAT results would be vacuous.
Solves ctl_prefix_only.cnf.gz with CaDiCaL and checks the returned model against every clause."""
import gzip
import json
import os
import time

from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    cls = []
    cur = []
    with gzip.open(os.path.join(HERE, 'ctl_prefix_only.cnf.gz'), 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    cls.append(cur); cur = []
                else:
                    cur.append(v)
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cls) as s:
        ok = s.solve()
        m = s.get_model() if ok else None
    res = {'clauses': len(cls), 'sat': ok, 'seconds': round(time.time() - t0, 2)}
    if ok:
        pos = set(l for l in m if l > 0)
        val = lambda l: (l in pos) if l > 0 else ((-l) not in pos)
        res['model_satisfies_all'] = all(any(val(l) for l in c) for c in cls)
    print(json.dumps(res))
    with open(os.path.join(HERE, 'r2_prefix_sat.json'), 'w') as g:
        json.dump(res, g, indent=1)


if __name__ == '__main__':
    main()
