#!/bin/zsh
# Track B2 robustness replicates: the exact-only loop from scratch with other SAT solvers and
# random initial phases; each run is then re-solved from scratch with only its exact cores
# (DRAT proof checked by ./drup_check) and its certificates are checked by both checkers.
set -u
HERE=${0:A:h}
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd $HERE
for spec in "glucose4 none" "cadical195 1" "maplechrono 2" "minisat22 3"; do
  parts=(${=spec}); solver=$parts[1]; seed=$parts[2]
  name=rep_${solver}_s${seed}
  dir=runs/$name
  mkdir -p $dir/certificates $dir/provisional $dir/proof
  args=(--state $dir/state.json --cert-dir $dir/certificates --prov-dir $dir/provisional --solver $solver
        --workers 2 --time-limit 900 --tag B2r)
  [[ $seed != none ]] && args+=(--phase-seed $seed)
  echo "=== $name"
  $PY exact_cegar4x11.py $args > $dir/cegar.log 2>&1
  tail -2 $dir/cegar.log
  $PY ../certify/check_certificates.py $dir/certificates --cores B2r=$dir/state.json > $dir/check_B1.log 2>&1; tail -1 $dir/check_B1.log
  $PY check_comb_independent.py $dir/state.json $dir/certificates > $dir/check_B2.log 2>&1; tail -1 $dir/check_B2.log
  $PY final_check.py $dir/state.json --proof --out $dir/proof --name P4B11_$name --cert-dir $dir/certificates > $dir/final_check.log 2>&1; tail -1 $dir/final_check.log
  ./drup_check $dir/proof/P4B11_$name.cnf.gz $dir/proof/P4B11_$name.drat.gz > $dir/drup_check.log 2>&1; tail -1 $dir/drup_check.log
done
echo "=== replicates done"
