#!/usr/bin/env python3
"""C2: re-solve the archived CNF once with a fresh pysat Cadical195 object (with_proof=True, one solve call)
and compare the proof with the archived proof/P4B11_B2.drat.gz.  usage: regen_cadical_proof.py CNF ARCHIVED_DRAT OUT_DRAT OUT_JSON"""
import hashlib, json, sys, time
from pysat.formula import CNF
from pysat.solvers import Solver
import pysat
f = CNF(from_file=sys.argv[1])
t0 = time.time()
s = Solver(name='cadical195', bootstrap_with=f.clauses, with_proof=True)
ok = s.solve()
pr = [l.strip() for l in s.get_proof()] if ok is False else []
s.delete()
dt = time.time() - t0
with open(sys.argv[3], 'w') as g:
    for l in pr:
        g.write(l + '\n')
arch = [l.rstrip('\n') for l in open(sys.argv[2])]
res = {'pysat_version': getattr(pysat, '__version__', '?'), 'result': {True: 'SAT', False: 'UNSAT', None: '?'}[ok],
       'seconds': round(dt, 1), 'proof_lines': len(pr), 'lemmas': sum(1 for l in pr if not l.startswith('d')),
       'deletions': sum(1 for l in pr if l.startswith('d')), 'archived_lines': len(arch),
       'identical_to_archived': pr == arch,
       'md5_new': hashlib.md5(('\n'.join(pr) + '\n').encode()).hexdigest(),
       'md5_archived': hashlib.md5(('\n'.join(arch) + '\n').encode()).hexdigest()}
print(json.dumps(res, indent=1))
json.dump(res, open(sys.argv[4], 'w'), indent=1)
