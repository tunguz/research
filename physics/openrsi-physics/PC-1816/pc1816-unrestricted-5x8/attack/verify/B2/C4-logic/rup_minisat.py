#!/usr/bin/env python3
"""Second, independent forward RUP check of a DRAT proof, using MiniSat's unit propagation (pysat
minisat22 'propagate', no search is ever run) instead of B2's drup_check.c.

For each proof lemma L (deletions ignored -- sound for RUP, the clause set only grows by implied
clauses): require that unit propagation of the formula + previously accepted lemmas under the
assumptions {-l : l in L} conflicts; then add L.  Accept iff the clause database reaches a top-level
conflict (add_clause returns False / propagate([]) conflicts) with no failed lemma.

usage: rup_minisat.py FORMULA.cnf.gz PROOF.drat.gz [--max-lemmas N]
"""
import argparse
import gzip
import json
import sys
import time


def read_cnf(path):
    cl = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            line = line.strip()
            if not line or line[0] in 'cp':
                continue
            v = list(map(int, line.split()))
            assert v[-1] == 0
            cl.append(v[:-1])
    return cl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('formula')
    ap.add_argument('proof')
    ap.add_argument('--max-lemmas', type=int, default=0)
    a = ap.parse_args()
    from pysat.solvers import Solver
    t0 = time.time()
    cnf = read_cnf(a.formula)
    s = Solver(name='minisat22')
    ok = True
    for c in cnf:
        if not s.add_clause(c, no_return=False):
            ok = False
    res = {'formula': a.formula, 'proof': a.proof, 'formula_clauses': len(cnf), 'refuted_by_formula_alone': not ok}
    nlem = ndel = nfail = 0
    refuted_at = 0 if not ok else -1
    first_fail = None
    with gzip.open(a.proof, 'rt') as f:
        for line in f:
            line = line.strip()
            if not line or line[0] == 'c':
                continue
            if line[0] == 'd':
                ndel += 1
                continue
            v = list(map(int, line.split()))
            assert v[-1] == 0, line
            lem = v[:-1]
            nlem += 1
            if refuted_at >= 0:
                continue
            if len(lem) == 0:
                st, _ = s.propagate(assumptions=[])
                if st:
                    nfail += 1
                    first_fail = {'lemma': nlem, 'clause': lem}
                    break
                refuted_at = nlem
                continue
            st, _ = s.propagate(assumptions=[-l for l in lem])
            if st:
                nfail += 1
                first_fail = {'lemma': nlem, 'clause': lem}
                break
            if not s.add_clause(lem, no_return=False):
                refuted_at = nlem
            if a.max_lemmas and nlem >= a.max_lemmas:
                break
            if nlem % 20000 == 0:
                print(f'  {nlem} lemmas ok, {time.time() - t0:.0f}s', flush=True)
    if refuted_at < 0 and nfail == 0:
        st, _ = s.propagate(assumptions=[])
        if not st:
            refuted_at = nlem
    res.update({'lemmas_read': nlem, 'deletions_ignored': ndel, 'failures': nfail, 'first_failure': first_fail,
                'top_level_conflict_at_lemma': refuted_at, 'seconds': round(time.time() - t0, 1),
                'verdict': 'VERIFIED' if (refuted_at >= 0 and nfail == 0) else 'NOT VERIFIED'})
    s.delete()
    print(json.dumps(res), flush=True)
    sys.exit(0 if res['verdict'] == 'VERIFIED' else 1)


if __name__ == '__main__':
    main()
