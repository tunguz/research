#!/usr/bin/env python3
"""Tiny sanity test of rupcheck: PHP(n+1,n) is UNSAT (proof must verify);
the same proof against PHP with one at-least-one clause removed (SAT) must fail."""
import itertools, subprocess, sys
from pysat.solvers import Solver
S = '/private/tmp/claude-501/s/047177606681/scratchpad/c4run2'
n = 6
v = lambda p, h: p * n + h + 1
cls = [[v(p, h) for h in range(n)] for p in range(n + 1)]
cls += [[-v(p, h), -v(q, h)] for h in range(n) for p, q in itertools.combinations(range(n + 1), 2)]
def write(fn, cs):
    with open(fn, 'w') as f:
        f.write(f'p cnf {(n + 1) * n} {len(cs)}\n')
        for c in cs: f.write(' '.join(map(str, c)) + ' 0\n')
with Solver(name='glucose4', bootstrap_with=cls, with_proof=True) as s:
    assert not s.solve(); proof = s.get_proof()
write(f'{S}/php.cnf', cls); write(f'{S}/php_sat.cnf', cls[1:])
with open(f'{S}/php.drat', 'w') as f:
    for l in proof: f.write(l.strip() + '\n')
for cnf in ('php.cnf', 'php_sat.cnf'):
    r = subprocess.run(['./rupcheck', f'{S}/{cnf}', f'{S}/php.drat'], capture_output=True, text=True)
    print(cnf, 'exit', r.returncode, r.stdout.strip().splitlines()[-1])
