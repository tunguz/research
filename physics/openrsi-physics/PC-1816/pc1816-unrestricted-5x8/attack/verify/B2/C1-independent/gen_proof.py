#!/usr/bin/env python3
"""Write my independent CNF (all 25 cores, given lex variant) as DIMACS and a solver proof (text DRAT)."""
import gzip
import json
import sys
import time

from pysat.solvers import Solver

import my_cnf as M


def main():
    state, lex, nrand, seed, solver, cnf_out, proof_out = sys.argv[1:8]
    allcores = [[tuple(map(tuple, e)) for e in C] for C in json.load(open(state))['cores']]
    clauses, pool, info, cross, groups = M.build(4, 11, allcores, lex, int(seed), int(nrand), 'totalizer')
    with open(cnf_out, 'w') as f:
        f.write(f'p cnf {pool.top} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
    t = time.time()
    with Solver(name=solver, bootstrap_with=clauses, with_proof=True) as s:
        r = s.solve()
        dt = time.time() - t
        proof = s.get_proof() if not r else []
    with open(proof_out, 'w') as f:
        for line in proof:
            f.write(line.strip() + '\n')
    ndel = sum(1 for l in proof if l.startswith('d'))
    print(json.dumps({'result': 'SAT' if r else 'UNSAT', 'seconds': round(dt, 1), 'proof_lines': len(proof),
                      'deletions': ndel, 'vars': pool.top, 'clauses': len(clauses),
                      'lex': lex, 'n_random': int(nrand), 'seed': int(seed), 'solver': solver}), flush=True)


if __name__ == '__main__':
    main()
