#!/usr/bin/env python3
"""C6 (round 2): independent forward-RUP re-check of a DRAT proof using MiniSat 2.2's propagation
engine (python-sat 'minisat22', Solver.propagate), i.e. not drup_check's code.

For every non-deletion proof line C (in order): require that unit propagation on the input clauses
plus the previously accepted lemmas, under the assumptions {-l : l in C}, yields a conflict
(propagate() returns status False); then add C.  Deletions are ignored (sound: RUP is monotone in the
clause set).  Accept iff the solver becomes inconsistent at top level (empty clause derived).

usage: r2_minisat_rup.py FORMULA.cnf.gz PROOF.drat.gz OUT.json [--skip-check]
  --skip-check : add lemmas without checking (negative control for the harness only)
"""
import gzip
import json
import sys
import time

from pysat.solvers import Solver


def main():
    fcnf, fproof, fout = sys.argv[1:4]
    skip = '--skip-check' in sys.argv
    t0 = time.time()
    s = Solver(name='minisat22')
    ok = True
    ncl = 0
    hdr = None
    with gzip.open(fcnf, 'rt') as f:
        cur = []
        for line in f:
            if line[0] == 'c':
                continue
            if line[0] == 'p':
                hdr = line.split()
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    ncl += 1
                    r = s.add_clause(cur, no_return=False)
                    if r is False:
                        ok = False
                    cur = []
                else:
                    cur.append(v)
    res = {'formula': fcnf, 'proof': fproof, 'header': hdr, 'clauses_read': ncl,
           'inconsistent_after_formula': not ok}
    nlem = ndel = nfail = 0
    first_fail = None
    refuted_at = 0 if not ok else None
    empty_seen = False
    with gzip.open(fproof, 'rt') as f:
        for line in f:
            tok = line.split()
            if not tok or tok[0] == 'c':
                continue
            if tok[0] == 'd':
                ndel += 1
                continue
            lits = [int(t) for t in tok]
            assert lits[-1] == 0, 'proof line not terminated by 0'
            lits = lits[:-1]
            nlem += 1
            if refuted_at is not None:
                if not lits:
                    empty_seen = True
                continue
            if not lits:
                empty_seen = True
                st, _ = s.propagate(assumptions=[])
                if st:
                    nfail += 1
                    first_fail = nlem
                    break
                refuted_at = nlem
                continue
            if not skip:
                st, _ = s.propagate(assumptions=[-l for l in lits])
                if st:
                    nfail += 1
                    first_fail = (nlem, lits)
                    break
            r = s.add_clause(lits, no_return=False)
            if r is False:
                refuted_at = nlem
            if nlem % 50000 == 0:
                print(f'{nlem} lemmas, {time.time() - t0:.1f}s', flush=True)
    # final top-level status
    if refuted_at is None:
        st, _ = s.propagate(assumptions=[])
        if not st:
            refuted_at = 'after-proof'
    res.update({'lemmas': nlem, 'deletions_ignored': ndel, 'failures': nfail, 'first_failure': first_fail,
                'refuted_at_lemma': refuted_at, 'empty_clause_line_seen': empty_seen,
                'skip_check_control': skip,
                'VERIFIED': (nfail == 0 and refuted_at is not None and not skip),
                'seconds': round(time.time() - t0, 1)})
    print(json.dumps(res))
    with open(fout, 'w') as g:
        json.dump(res, g, indent=1)


if __name__ == '__main__':
    main()
