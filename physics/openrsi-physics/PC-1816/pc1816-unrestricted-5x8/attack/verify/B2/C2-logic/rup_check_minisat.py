#!/usr/bin/env python3
"""Independent forward RUP check of a DRAT/DRUP proof, using MiniSat's unit-propagation engine
(python-sat Solver.propagate) instead of track B2's drup_check.c.  (C2 adversarial verification.)

Semantics (same as drup_check, which is the standard sound "ignore deletions" forward check):
  DB := input clauses; for every non-deletion proof line C in order:
    if DB already propagates to a top-level conflict -> skip (refuted);
    C must be RUP w.r.t. DB: unit propagation on DB + {-l : l in C} must conflict;
    then DB := DB + {C}.
  Accept iff DB reaches a top-level conflict and no lemma before that point failed.
Deletion lines are parsed (syntax-checked) and ignored; RUP is monotone in the clause set, so this
is sound.  The DIMACS files are parsed strictly: one clause per line, terminated by a single 0.

usage: rup_check_minisat.py CNF[.gz] PROOF[.gz] [solver-name]   (default minisat22)
"""
import gzip
import json
import sys
import time


def opener(p):
    return gzip.open(p, 'rt') if p.endswith('.gz') else open(p)


def main():
    cnf, proof = sys.argv[1], sys.argv[2]
    sname = sys.argv[3] if len(sys.argv) > 3 else 'minisat22'
    from pysat.solvers import Solver
    t0 = time.time()
    hdr = None
    nclauses = 0
    maxvar = 0
    s = Solver(name=sname)
    top_conflict_in_input = False
    with opener(cnf) as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                assert hdr is None
                hdr = line.split()
                assert hdr[:2] == ['p', 'cnf'] and len(hdr) == 4
                continue
            toks = [int(x) for x in line.split()]
            if not toks:
                continue
            assert toks[-1] == 0 and 0 not in toks[:-1], 'bad clause line: ' + line[:80]
            c = toks[:-1]
            assert len(c) > 0, 'empty input clause'
            nclauses += 1
            maxvar = max(maxvar, max(abs(l) for l in c))
            r = s.add_clause(c, no_return=False)
            if r is False:
                top_conflict_in_input = True
    assert hdr is not None
    out = {'cnf': cnf, 'proof': proof, 'solver_engine': sname, 'header_vars': int(hdr[2]),
           'header_clauses': int(hdr[3]), 'clauses_read': nclauses, 'max_var_in_cnf': maxvar,
           'input_refuted_by_up': top_conflict_in_input}
    st0, _ = s.propagate(assumptions=[])
    out['input_top_level_up_conflict'] = (not st0)
    nlem = ndel = 0
    refuted_at = 0 if (top_conflict_in_input or not st0) else None
    fail = None
    maxvar_proof = 0
    with opener(proof) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith('c'):
                continue
            if line.startswith('d'):
                toks = [int(x) for x in line[1:].split()]
                assert toks and toks[-1] == 0 and 0 not in toks[:-1], 'bad deletion line: ' + line[:80]
                ndel += 1
                continue
            toks = [int(x) for x in line.split()]
            assert toks and toks[-1] == 0 and 0 not in toks[:-1], 'bad lemma line: ' + line[:80]
            lem = toks[:-1]
            nlem += 1
            if lem:
                maxvar_proof = max(maxvar_proof, max(abs(l) for l in lem))
            if refuted_at is not None or fail is not None:
                continue
            if not lem:
                st, _ = s.propagate(assumptions=[])
                if st:
                    fail = nlem
                else:
                    refuted_at = nlem
                continue
            st, _ = s.propagate(assumptions=[-l for l in lem])
            if st:                     # no conflict: lemma is not RUP
                fail = nlem
                out['failed_lemma'] = lem
                continue
            r = s.add_clause(lem, no_return=False)
            if r is False:
                refuted_at = nlem
            else:
                st2, _ = s.propagate(assumptions=[])
                if not st2:
                    refuted_at = nlem
            if nlem % 20000 == 0:
                print(json.dumps({'progress_lemma': nlem, 'seconds': round(time.time() - t0, 1)}), flush=True)
    s.delete()
    out.update({'lemmas_read': nlem, 'deletions_read_and_ignored': ndel, 'max_var_in_proof': maxvar_proof,
                'first_failed_lemma': fail, 'top_level_conflict_at_lemma': refuted_at,
                'verified': (refuted_at is not None and (fail is None or fail > refuted_at)),
                'seconds': round(time.time() - t0, 1)})
    print(json.dumps(out), flush=True)
    return 0 if out['verified'] else 1


if __name__ == '__main__':
    sys.exit(main())
