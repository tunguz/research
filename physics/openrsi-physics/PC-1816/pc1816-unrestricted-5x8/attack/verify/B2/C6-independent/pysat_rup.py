#!/usr/bin/env python3
"""Third, implementation-independent RUP re-check of a DRAT proof using MiniSat's propagation engine
(python-sat Solver.propagate, no search, no learning).  Deletions are ignored (sound: every stored
clause is implied by the formula; unit propagation is monotone in the clause set).

For each lemma C (until a level-0 conflict appears): propagate(assumptions = negation of C) must
return a conflict (status False); then C is added with add_clause (MiniSat simplifies at level 0 and
propagates new units immediately).  A level-0 conflict shows as add_clause returning False.

usage: pysat_rup.py CNF_PLAIN DRAT_PLAIN OUT_JSON [SOLVER=minisat22] [TIME_LIMIT_S=900]
"""
import json
import sys
import time

from pysat.solvers import Solver


def clauses_of(fn, proof=False):
    with open(fn) as f:
        for line in f:
            if not line.strip() or line[0] in 'cp':
                continue
            isdel = False
            if proof and line[0] == 'd':
                isdel = True
                line = line[1:]
            toks = [int(t) for t in line.split()]
            assert toks[-1] == 0, line
            yield isdel, toks[:-1]


def main():
    cnf_fn, drat_fn, out_fn = sys.argv[1:4]
    name = sys.argv[4] if len(sys.argv) > 4 else 'minisat22'
    tlim = float(sys.argv[5]) if len(sys.argv) > 5 else 900.0
    t0 = time.time()
    s = Solver(name=name)
    ok = True
    ncl = 0
    for _, c in clauses_of(cnf_fn):
        ncl += 1
        r = s.add_clause(c, no_return=False)
        if r is False:
            ok = False
    res = {'solver': name, 'formula_clauses': ncl, 'formula_level0_conflict': not ok}
    nlem = ndel = nchk = nfail = 0
    first_fail = -1
    conflict_at = 0 if not ok else -1
    timed_out = False
    for isdel, c in clauses_of(drat_fn, proof=True):
        if isdel:
            ndel += 1
            continue
        nlem += 1
        if conflict_at >= 0:
            continue
        if time.time() - t0 > tlim:
            timed_out = True
            break
        nchk += 1
        st, _ = s.propagate(assumptions=[-l for l in c])
        if st:  # no conflict -> not RUP
            nfail += 1
            if first_fail < 0:
                first_fail = nlem
            continue
        r = s.add_clause(c, no_return=False)
        if r is False:
            conflict_at = nlem
        if nlem % 20000 == 0:
            print(f'{nlem} lemmas, {nchk} checked, {nfail} failures, {time.time()-t0:.1f}s', flush=True)
    res.update({'lemma_lines_seen': nlem, 'deletion_lines_seen': ndel, 'rup_checks': nchk, 'failures': nfail,
                'first_failure': first_fail, 'level0_conflict_at_lemma': conflict_at, 'timed_out': timed_out,
                'seconds': round(time.time() - t0, 1),
                'verified': (nfail == 0 and conflict_at >= 0 and not timed_out)})
    json.dump(res, open(out_fn, 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
