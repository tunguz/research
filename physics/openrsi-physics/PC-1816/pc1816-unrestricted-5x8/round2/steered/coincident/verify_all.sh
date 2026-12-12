#!/bin/zsh
# Track M2 replay: re-verify the coincident-ray 4x11 (and 3xB) results end to end.
#  1. certificates: B2's 25 edge-only cores with B1's checker and this track's check_coinc.py;
#     the fresh run's 27 cores (coincidence / non-coincidence premises) with check_coinc.py;
#  2. regenerate both CNFs, re-solve (CaDiCaL with DRAT, glucose4, minisat22);
#  3. audit: CNF file == build + lex + full orbits; lex-leader premises (generator invariance);
#  4. DRAT check with drup_check (compiled from attack/exact/cegar4x11/drup_check.c);
#  5. consistency tests: rule clauses on structured configurations, coverage encoding vs semantics.
set -eu
HERE=${0:A:h}
PY=${PY:-/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd $HERE
[[ -x ./drup_check ]] || cc -O2 -o drup_check ../../../attack/exact/cegar4x11/drup_check.c -lz
echo "== 1a. B2 certificates, B1 checker";  $PY ../../../attack/exact/certify/check_certificates.py ../../../attack/exact/cegar4x11/certificates --cores B2=../../../attack/exact/cegar4x11/state_fresh.json | tail -1
echo "== 1b. fresh-run certificates";      $PY check_coinc.py certs/P4B11_fresh --cores runs/P4B11_fresh.json | tail -1
echo "== 2a. route A (B2 cores), regenerated into proof_regen/";  $PY final_c.py --P 4 --B 11 --b2 --name P4B11_coinc_B2 --out proof_regen --cross glucose4,minisat22 | tail -3
echo "== 2b. route B (fresh cores), regenerated into proof_regen/"; $PY final_c.py --P 4 --B 11 --state runs/P4B11_fresh.json --cert-dir certs/P4B11_fresh --name P4B11_coinc_fresh --out proof_regen --cross glucose4,minisat22 | tail -3
cmp <(gzip -dc proof/P4B11_coinc_B2.cnf.gz) <(gzip -dc proof_regen/P4B11_coinc_B2.cnf.gz) && echo "route A CNF identical to archived"
cmp <(gzip -dc proof/P4B11_coinc_fresh.cnf.gz) <(gzip -dc proof_regen/P4B11_coinc_fresh.cnf.gz) && echo "route B CNF identical to archived"
echo "== 3. audits";                       $PY cnf_audit_c.py proof/P4B11_coinc_B2.cnf.gz --P 4 --B 11 --b2
$PY cnf_audit_c.py proof/P4B11_coinc_fresh.cnf.gz --P 4 --B 11 --state runs/P4B11_fresh.json --cert-dir certs/P4B11_fresh
$PY audit_c.py --P 4 --B 11 --b2
echo "== 4. DRAT checks of the archived proofs (about 10 and 5 min)"
./drup_check proof/P4B11_coinc_B2.cnf.gz proof/P4B11_coinc_B2.drat.gz | tail -1
./drup_check proof/P4B11_coinc_fresh.cnf.gz proof/P4B11_coinc_fresh.drat.gz | tail -1
echo "== 5. consistency tests";            $PY rules_test.py --trials 2000 --seed 11 --out logs/rules_test_replay.json
$PY enc_test.py --P 4 --samples 100 --seed 12
