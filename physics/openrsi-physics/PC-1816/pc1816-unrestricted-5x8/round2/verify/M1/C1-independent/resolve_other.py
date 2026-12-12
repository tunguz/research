#!/usr/bin/env python3
"""Re-solve a dumped DIMACS CNF (gz) with other SAT solvers; optionally write a DRAT proof (cadical195)."""
import gzip, sys, time, json
from pysat.formula import CNF
from pysat.solvers import Solver
path = sys.argv[1]
solvers = sys.argv[2].split(',')
proof_out = sys.argv[3] if len(sys.argv) > 3 else None
cls = []
with gzip.open(path, 'rt') as f:
    for line in f:
        if line.startswith(('c', 'p')):
            continue
        l = [int(t) for t in line.split()][:-1]
        cls.append(l)
res = {}
for name in solvers:
    t0 = time.time()
    kw = {'with_proof': True} if (proof_out and name == 'cadical195') else {}
    with Solver(name=name, bootstrap_with=cls, **kw) as s:
        r = s.solve()
        res[name] = {'result': 'SAT' if r else 'UNSAT', 'seconds': round(time.time() - t0, 2)}
        if kw and not r:
            pr = s.get_proof()
            with open(proof_out, 'w') as f:
                for line in pr:
                    f.write(line + '\n')
            res[name]['proof_lines'] = len(pr)
    print(name, res[name], flush=True)
json.dump(res, open(path.replace('.cnf.gz', '') + '_resolve.json', 'w'), indent=1)
