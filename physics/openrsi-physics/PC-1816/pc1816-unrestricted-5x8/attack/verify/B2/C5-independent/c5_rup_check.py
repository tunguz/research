#!/usr/bin/env python3
"""Independent forward RUP check of a text DRAT proof (verifier code, not track B2's drup_check).

Oracle: MiniSat 2.2 unit propagation through python-sat's Solver.propagate (prop_check), which
reports a conflict when an assumption is already false or propagation hits a conflicting clause.
Every added lemma L is accepted only if propagating the negation of L on (original clauses +
previously accepted lemmas) yields a conflict; then L is added.  Deletion lines are IGNORED: this
keeps a superset of the clauses the proof says are available, which is sound for RUP lemmas
(every kept clause is an original clause or an accepted, hence implied, lemma).  RAT-only lemmas
would be rejected (the check is RUP-only).  The proof is accepted iff the empty clause is reached
and is RUP, i.e. propagation alone on the final database gives a conflict.

usage: c5_rup_check.py CNF.gz DRAT.gz [--time-limit S]
"""
import gzip
import json
import sys
import time

from pysat.solvers import Solver


def main():
    cnf_path, drat_path = sys.argv[1], sys.argv[2]
    tl = float(sys.argv[sys.argv.index('--time-limit') + 1]) if '--time-limit' in sys.argv else 1e9
    t0 = time.time()
    s = Solver(name='minisat22')
    ncls = 0
    nv = 0
    with gzip.open(cnf_path, 'rt') as f:
        for line in f:
            if not line.strip() or line[0] in 'cp':
                if line.startswith('p cnf'):
                    nv = int(line.split()[2])
                continue
            lits = [int(x) for x in line.split()]
            assert lits[-1] == 0
            s.add_clause(lits[:-1])
            ncls += 1
    added = deleted = 0
    empty_ok = False
    status = 'incomplete'
    with gzip.open(drat_path, 'rt') as f:
        for ln, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            if line[0] == 'd':
                deleted += 1
                continue
            lits = [int(x) for x in line.split()]
            assert lits[-1] == 0, (ln, line)
            lits = lits[:-1]
            st, _ = s.propagate(assumptions=[-l for l in lits])
            if st:      # no conflict: lemma is not RUP
                status = f'FAILED at proof line {ln + 1}: lemma {lits[:12]}... is not RUP'
                break
            added += 1
            if not lits:
                empty_ok = True
                status = 'VERIFIED (empty clause RUP)'
                break
            s.add_clause(lits)
            if time.time() - t0 > tl:
                status = f'time limit at proof line {ln + 1}'
                break
    if status == 'incomplete' and not empty_ok:
        # proof ended without an explicit empty clause: final database must propagate to conflict
        st, _ = s.propagate(assumptions=[])
        status = 'VERIFIED (final propagation conflict, no explicit empty clause)' if not st else \
            'FAILED: proof ended without conflict'
    rec = {'cnf': cnf_path, 'drat': drat_path, 'vars': nv, 'clauses': ncls, 'lemmas_checked': added,
           'deletions_ignored': deleted, 'status': status, 'seconds': round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
