#!/bin/bash
# C6 (round 2): run both RUP checkers (my compile of drup_check.c; my MiniSat-propagation checker)
# on negative controls and on B2's main proof.  At most 2 processes at a time.
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
B1CNF=../../../exact/certify/sat_proof/P4B11_exact.cnf.gz
B1PRF=../../../exact/certify/sat_proof/P4B11_exact.drat.gz
B2CNF=../../../exact/cegar4x11/proof/P4B11_B2.cnf.gz
B2PRF=../../../exact/cegar4x11/proof/P4B11_B2.drat.gz
run() { # name cnf proof
  ( ./drup_check_mine "$2" "$3" > r2_ctl_$1.drup.log 2>&1; echo "exit=$?" >> r2_ctl_$1.drup.log ) &
  ( $PY r2_minisat_rup.py "$2" "$3" r2_ctl_$1.minisat.json > r2_ctl_$1.minisat.log 2>&1; echo "exit=$?" >> r2_ctl_$1.minisat.log ) &
  wait
}
run prefix_only ctl_prefix_only.cnf.gz $B1PRF
run noX4 ctl_noX4.cnf.gz $B1PRF
run mutproof $B1CNF ctl_mut_proof.drat.gz
run B1proof_on_B2cnf $B2CNF $B1PRF
run B2main $B2CNF $B2PRF
echo done
