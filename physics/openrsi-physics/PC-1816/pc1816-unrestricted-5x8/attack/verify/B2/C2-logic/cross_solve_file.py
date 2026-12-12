#!/usr/bin/env python3
"""Re-solve the CNF *file* (not final_check's in-memory clause list) with several python-sat solvers,
one after another (C2 adversarial verification).  Also re-solves with the image clauses of each single
core removed is NOT done here (that is about core usage, not about C2).

usage: cross_solve_file.py CNF_GZ solver1,solver2,...
"""
import gzip
import json
import sys
import time


def main():
    path, names = sys.argv[1], sys.argv[2].split(',')
    from pysat.solvers import Solver
    clauses = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            t = [int(x) for x in line.split()]
            assert t[-1] == 0 and 0 not in t[:-1]
            clauses.append(t[:-1])
    for n in names:
        t0 = time.time()
        s = Solver(name=n, bootstrap_with=clauses)
        r = s.solve()
        s.delete()
        print(json.dumps({'solver': n, 'clauses': len(clauses),
                          'result': {True: 'SAT', False: 'UNSAT'}[r], 'seconds': round(time.time() - t0, 1)}), flush=True)


if __name__ == '__main__':
    main()
