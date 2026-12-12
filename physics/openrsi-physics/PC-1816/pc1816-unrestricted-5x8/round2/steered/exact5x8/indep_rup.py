#!/usr/bin/env python3
"""Second, independent RUP check of a DRAT proof using MiniSat's unit propagation (python-sat).

Every lemma C of the proof (deletions ignored: RUP is monotone in the clause set) must make unit
propagation conflict on  F + earlier lemmas + not(C); the proof is accepted once propagation at the
top level conflicts.  This shares no code with drup_check.c.
usage: indep_rup.py NAME.cnf.gz NAME.drat.gz [--time-limit SECONDS]
"""
import gzip
import json
import sys
import time


def clauses_of(path):
    with gzip.open(path, 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    yield cur
                    cur = []
                else:
                    cur.append(x)


def main():
    cnf, prf = sys.argv[1], sys.argv[2]
    tl = float(sys.argv[sys.argv.index('--time-limit') + 1]) if '--time-limit' in sys.argv else 1e9
    from pysat.solvers import Solver
    t0 = time.time()
    s = Solver(name='minisat22')
    n = 0
    for c in clauses_of(cnf):
        s.add_clause(c)
        n += 1
    checked = failed = 0
    refuted_at = None
    status = 'incomplete'
    with gzip.open(prf, 'rt') as f:
        for line in f:
            line = line.strip()
            if not line or line[0] == 'd' or line[0] == 'c':
                continue
            lits = [int(t) for t in line.split()[:-1]]
            if refuted_at is None:
                st, _ = s.propagate(assumptions=[])
                if st is False:
                    refuted_at = checked
                    status = 'VERIFIED'
                    break
            if lits and len(set(lits)) != len(lits) or any(-l in lits for l in lits):
                checked += 1
                continue
            st, _ = s.propagate(assumptions=[-l for l in lits])
            if st is not False:
                failed += 1
                status = 'NOT VERIFIED'
                print('lemma not RUP:', lits[:20], flush=True)
                break
            s.add_clause(lits) if lits else None
            checked += 1
            if not lits:
                refuted_at = checked
                status = 'VERIFIED'
                break
            if time.time() - t0 > tl:
                status = 'time limit'
                break
    if status == 'incomplete':
        st, _ = s.propagate(assumptions=[])
        status = 'VERIFIED' if st is False else 'NOT VERIFIED'
    out = {'cnf': cnf, 'proof': prf, 'input_clauses': n, 'lemmas_checked': checked, 'failures': failed,
           'top_level_conflict_after_lemma': refuted_at, 'status': status, 'seconds': round(time.time() - t0, 1)}
    print(json.dumps(out))


if __name__ == '__main__':
    main()
