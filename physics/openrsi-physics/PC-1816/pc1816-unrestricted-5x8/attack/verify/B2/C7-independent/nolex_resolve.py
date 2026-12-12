#!/usr/bin/env python3
"""C7 adversarial check: symmetry-free re-solve of B2's no-lex CNF with a solver B2 did not use.
The process arms SIGALRM with the DEFAULT disposition, so the kernel terminates it at the
deadline even while it is inside C code; a missing RESULT line in the log means 'no answer'.
usage: nolex_resolve.py CNF_GZ SOLVER SECONDS OUT_JSON"""
import gzip, json, signal, sys, time
from pysat.solvers import Solver


def main():
    path, name, secs, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    cls = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            lits = list(map(int, line.split()))
            assert lits[-1] == 0
            cls.append(lits[:-1])
    print(f'loaded {len(cls)} clauses from {path}', flush=True)
    t0 = time.time()
    signal.alarm(secs)          # default action: terminate the process
    print(f'START solver={name} time={time.ctime(t0)} deadline={secs}s', flush=True)
    with Solver(name=name, bootstrap_with=cls) as s:
        ok = s.solve()
        dt = time.time() - t0
        rec = {'cnf': path, 'solver': name, 'clauses': len(cls), 'result': 'SAT' if ok else 'UNSAT',
               'seconds': round(dt, 1)}
        if ok:
            rec['model_true_vars'] = [l for l in s.get_model() if l > 0]
    json.dump(rec, open(out, 'w'))
    print('RESULT', json.dumps({k: v for k, v in rec.items() if k != 'model_true_vars'}), flush=True)


if __name__ == '__main__':
    main()
