#!/bin/zsh
# C5 verifier: re-run track B2's four replicate exact-only loops from scratch, writing ONLY under
# this folder.  Identical arguments to ../../../exact/cegar4x11/run_replicates.sh except
# --workers 1 (the worker pool is used only by the numerical fallback) and output paths.
set -u
export PYTHONDONTWRITEBYTECODE=1
OUT=${0:A:h}
B2=$OUT/../../../exact/cegar4x11
B2=${B2:A}
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd $B2
for spec in "glucose4 none" "cadical195 1" "maplechrono 2" "minisat22 3"; do
  parts=(${=spec}); solver=$parts[1]; seed=$parts[2]
  name=rep_${solver}_s${seed}
  dir=$OUT/runs/$name
  mkdir -p $dir/certificates $dir/provisional $dir/proof
  args=(--state $dir/state.json --cert-dir $dir/certificates --prov-dir $dir/provisional --solver $solver
        --workers 1 --time-limit 900 --tag B2r)
  [[ $seed != none ]] && args+=(--phase-seed $seed)
  echo "=== $name  $(date +%T)"
  $PY exact_cegar4x11.py $args > $dir/cegar.log 2>&1
  tail -2 $dir/cegar.log
  $PY ../certify/check_certificates.py $dir/certificates --cores B2r=$dir/state.json > $dir/check_B1.log 2>&1; tail -1 $dir/check_B1.log
  $PY check_comb_independent.py $dir/state.json $dir/certificates > $dir/check_B2.log 2>&1; tail -1 $dir/check_B2.log
  $PY final_check.py $dir/state.json --proof --out $dir/proof --name P4B11_$name --cert-dir $dir/certificates > $dir/final_check.log 2>&1; tail -1 $dir/final_check.log
  ./drup_check $dir/proof/P4B11_$name.cnf.gz $dir/proof/P4B11_$name.drat.gz > $dir/drup_check.log 2>&1; tail -2 $dir/drup_check.log
done
echo "=== replicates done $(date +%T)"
