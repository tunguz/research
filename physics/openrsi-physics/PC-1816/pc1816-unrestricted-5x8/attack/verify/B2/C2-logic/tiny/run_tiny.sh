#!/bin/bash
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
for c in "unsat good" "unsat short" "sat bad" "sat2 good"; do
  set -- $c
  echo "== $1 $2"
  $PY rup_check_minisat.py tiny/$1.cnf tiny/$2.drat | tail -1 | $PY -c "import json,sys; d=json.loads(sys.stdin.read()); print('minisat-rup verified=',d['verified'], 'fail=',d['first_failed_lemma'], 'refuted_at=',d['top_level_conflict_at_lemma'])"
  ./drup_check_mine tiny/$1.cnf tiny/$2.drat | tail -1
done
