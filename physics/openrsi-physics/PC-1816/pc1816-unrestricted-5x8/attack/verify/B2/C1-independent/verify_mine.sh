#!/bin/sh
# Re-run the independent C1 checks (about 6-8 minutes, at most 2 processes). Run from this folder.
PY=${PY:-/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python}
T=../../../exact/cegar4x11
set -e
cc -O2 -o myrup myrup.c
$PY my_closure.py $T/state_fresh.json closure_results.json              # own exact closure: 25/25 contradictions
$PY my_certcheck.py $T/certificates $T/state_fresh.json runs/certcheck.json   # own step check of track certificates
$PY soundness_test.py runs/soundness_test.json                          # closure never fires on realizable configs
$PY equiv_test.py runs/equiv_test.json 2000                             # my encoding == graph_sat on (edges, groups)
$PY invariance_mine.py runs/invariance_mine.json $T/state_fresh.json     # lex-leader premise for my encoding
$PY controls.py $T/state_fresh.json runs/controls_drop1.json 90          # drop-one controls: SAT expected
$PY my_cnf.py --state $T/state_fresh.json --cores all --lex shuffle --lex-seed 12345 --out runs/all_lexshuffle_cadical.json
$PY gen_proof.py $T/state_fresh.json natural 1000 99 cadical195 proof/my_natural_r1000.cnf proof/my_natural_r1000.drat
./myrup proof/my_natural_r1000.cnf proof/my_natural_r1000.drat           # VERIFIED expected
$PY audit_track_cnf.py $T/state_fresh.json $T/proof/P4B11_B2.cnf.gz $T/proof/P4B11_B2.drat.gz runs/audit_track_cnf.json
./myrup proof/track_P4B11_B2.cnf proof/track_P4B11_B2.drat               # VERIFIED expected
$PY my_cnf.py --state $T/state_fresh.json --cores 1,3,5,6,7,8,9,10,12,13,14,15,17,18,19,20,21,23,24 \
    --lex natural --n-random 1000 --lex-seed 99 --dimacs proof/neg_control_sat19.cnf --out runs/neg_control_sat19.json
./myrup proof/neg_control_sat19.cnf proof/my_natural_r1000.drat || echo "negative control rejected (expected)"
