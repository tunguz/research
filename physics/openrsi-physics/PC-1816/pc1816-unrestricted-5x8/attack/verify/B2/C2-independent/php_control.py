#!/usr/bin/env python3
"""C2 extra control: pigeonhole PHP(7,6) (pysat genhard) with a CaDiCaL 1.9.5 proof; valid proof must be accepted,
the proof with every lemma dropped (deletions + final empty clause only) and the proof without its first 30% of
lines must be rejected (PHP has no short resolution refutation, so neither can be a complete RUP proof)."""
import json, os, subprocess, sys
from pysat.examples.genhard import PHP
from pysat.solvers import Solver
S = '/private/tmp/claude-501/s/047177606681/scratchpad/c2v'
HERE = os.path.dirname(os.path.abspath(__file__))
f = PHP(6)
open(f'{S}/php.cnf', 'w').write(f'p cnf {f.nv} {len(f.clauses)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in f.clauses))
s = Solver(name='cadical195', bootstrap_with=f.clauses, with_proof=True); assert s.solve() is False
pr = [l.strip() for l in s.get_proof()]; s.delete()
open(f'{S}/php.drat', 'w').write('\n'.join(pr) + '\n')
open(f'{S}/php_nolemmas.drat', 'w').write('\n'.join(l for l in pr if l.startswith('d') or l == '0') + '\n')
open(f'{S}/php_cut30.drat', 'w').write('\n'.join(pr[int(0.3 * len(pr)):]) + '\n')
res = {'php_vars': f.nv, 'php_clauses': len(f.clauses), 'proof_lines': len(pr)}
for name, prf, exp in (('valid', 'php.drat', True), ('lemmas_removed', 'php_nolemmas.drat', False), ('first30pct_removed', 'php_cut30.drat', False)):
    out = {}
    for chk, b in (('rupfwd', os.path.join(HERE, 'rupfwd')), ('track_drup_check', f'{S}/drup_check_track')):
        r = subprocess.run([b, f'{S}/php.cnf', f'{S}/{prf}'], capture_output=True, text=True)
        out[chk] = any(l.strip() == 's VERIFIED' for l in r.stdout.splitlines())
    res[name] = {'expect': exp, **out}
    print(name, res[name], flush=True)
json.dump(res, open(os.path.join(HERE, 'logs/php_control.json'), 'w'), indent=1)
