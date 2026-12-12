#!/usr/bin/env python3
"""C4 step 4: a refutation of the 20-core formula that does not use the track's proof at all.

Solves my regenerated CNF (regen_minimal.cnf, from c4_build.py) with a solver other than
cadical195 (default glucose4) with DRUP proof logging, writes the proof to
fresh_<solver>.drat, to be checked with my own checker: ./c4_rup regen_minimal.cnf < fresh_<solver>.drat
A wall-clock limit is enforced via solver interrupt.

usage: c4_fresh_proof.py [SOLVER] [LIMIT_SECONDS]
"""
import json
import os
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else 'glucose4'
    limit = float(sys.argv[2]) if len(sys.argv) > 2 else 900.0
    from pysat.formula import CNF
    from pysat.solvers import Solver
    f = CNF(from_file=os.path.join(HERE, 'regen_minimal.cnf'))
    t0 = time.time()
    with Solver(name=name, bootstrap_with=f.clauses, with_proof=True) as s:
        timer = threading.Timer(limit, s.interrupt)
        timer.start()
        res = s.solve_limited(expect_interrupt=True)
        timer.cancel()
        dt = time.time() - t0
        out = {'solver': name, 'clauses': len(f.clauses), 'nv': f.nv, 'result': {True: 'SAT', False: 'UNSAT', None: 'INTERRUPTED'}[res],
               'seconds': round(dt, 1), 'stats': s.accum_stats()}
        if res is False:
            pr = s.get_proof()
            with open(os.path.join(HERE, f'fresh_{name}.drat'), 'w') as g:
                for line in pr:
                    g.write(line.strip() + '\n')
            out['proof_lines'] = len(pr)
    with open(os.path.join(HERE, f'fresh_{name}.json'), 'w') as g:
        json.dump(out, g, indent=1)
    print(json.dumps(out), flush=True)


if __name__ == '__main__':
    main()
