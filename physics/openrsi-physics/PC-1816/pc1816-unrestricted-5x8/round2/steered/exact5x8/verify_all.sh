#!/bin/zsh
# Track M1 replay of the exact closure-only results (single process, about 3 minutes):
#   P=4, B=11 ; P=4, B=174 (no cardinality bound: any number of Bob settings) ; P=3, B=63 (any).
# For each: regenerate the CNF (graph_sat + symbreak lex + closure CNF, no cores), solve with CaDiCaL
# producing a DRAT proof, check the proof with drup_check, check every closure clause against the
# schemas (check_closure_cnf.py, standard library only), and check the lex-leader premises.
# Then run the negative controls of the checkers.
set -eu
HERE=${0:A:h}
PY=${PY:-/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd $HERE
[[ -x ./drup_check ]] || cc -O2 -o drup_check drup_check.c -lz
for spec in "4 11 p4b11 P4B11_M1" "4 174 p4all P4Ball_M1" "3 63 p3all P3Ball_M1"; do
  set -- ${=spec}
  P=$1; B=$2; R=$3; N=$4
  echo "== P=$P B=$B"
  rm -rf runs/$R && mkdir -p runs/$R
  $PY exact_loop.py --P $P --B $B --workers 1 --per-round 1 --state runs/$R/state.json \
      --cert-dir runs/$R/certificates --time-limit 250 | grep -v worker | tail -1
  $PY final_check.py runs/$R/state.json --proof --cross glucose4 --out proof --name $N \
      --cert-dir runs/$R/certificates | tail -2
  ./drup_check proof/$N.cnf.gz proof/$N.drat.gz | tail -1
  $PY check_closure_cnf.py proof/$N --no-distinct | tail -1
  $PY lex_premise_m1.py proof/$N runs/$R/state.json | tail -1
done
for spec in "4 174 P4Ball_coinc_M1" "3 63 P3Ball_coinc_M1" "4 11 P4B11_coinc_M1"; do
  set -- ${=spec}
  P=$1; B=$2; N=$3
  echo "== no distinct-ray assumption (coincident_model): P=$P B=$B"
  mkdir -p runs/coinc
  echo "{\"P\": $P, \"B\": $B, \"cores\": [], \"lazy_images\": [], \"full_max\": 3, \"provisional\": []}" > runs/coinc/state_P${P}B${B}.json
  $PY coinc_proof.py $P $B $N | tail -2
  ./drup_check proof/$N.cnf.gz proof/$N.drat.gz | tail -1
  $PY check_closure_cnf.py proof/$N --no-distinct | tail -1
  $PY lex_premise_m1.py proof/$N runs/coinc/state_P${P}B${B}.json --model coincident | tail -1
done
echo "== independent RUP re-check (MiniSat propagation via python-sat) of the coincident-model proofs"
for N in P3Ball_coinc_M1 P4Ball_coinc_M1; do $PY indep_rup.py proof/$N.cnf.gz proof/$N.drat.gz | tail -1; done
echo "== negative controls"
$PY negative_controls.py | tail -2
