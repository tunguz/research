#!/bin/bash
# Verifier C5-independent: re-runs all independent checks of claim C5 (track B2 replicates).
# Uses at most 2 concurrent processes. Reads track files; writes only into this folder.
set -u
H=$(cd "$(dirname "$0")" && pwd)
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd "$H"
mkdir -p logs controls
cc -O2 -o rupcheck rupcheck.c 2>/dev/null
./run_rup.sh                                              # 4 replicate proofs, own RUP checker (~1.5 min)
$PY closure_check.py            > logs/closure_check.log 2>&1        # own closure on 151 candidates + 151 cores
$PY closure_soundness_control.py > logs/closure_soundness.log 2>&1   # realizable configs must not be refuted
$PY cnf_audit_independent.py    > logs/cnf_audit.log 2>&1            # CNF = base + lex + recomputed orbits
$PY loop_consistency.py         > logs/loop_consistency.log 2>&1     # loop order + set_phases effect
$PY my_cert_check.py            > logs/my_cert_check.log 2>&1        # third certificate checker + mutations
grep -h "^s " logs/rup_rep_*.log; tail -n1 logs/closure_check.log logs/my_cert_check.log
