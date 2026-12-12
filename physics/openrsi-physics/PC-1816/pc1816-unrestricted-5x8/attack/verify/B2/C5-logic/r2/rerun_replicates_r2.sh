#!/bin/zsh
# C5-logic r2: re-run the four replicate exact-only loops from scratch into this folder (track B2's
# exact_cegar4x11.py, unmodified, same options as run_replicates.sh except --workers 1 so that at most
# 2 processes run: the worker pool is only used by the numerical fallback, which the first branch never
# reaches).  Then regenerate each exact-only CNF + CaDiCaL DRAT proof with final_check.py.
# Files go to r2/runs/<name>/ only.
set -u
HERE=${0:A:h}
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
B2=$HERE/../../../../exact/cegar4x11
for spec in "glucose4 none" "cadical195 1" "maplechrono 2" "minisat22 3"; do
  parts=(${=spec}); solver=$parts[1]; seed=$parts[2]
  name=rep_${solver}_s${seed}
  dir=$HERE/runs/$name
  rm -rf $dir; mkdir -p $dir/certificates $dir/provisional $dir/proof
  args=(--state $dir/state.json --cert-dir $dir/certificates --prov-dir $dir/provisional --solver $solver
        --workers 1 --time-limit 900 --tag B2r)
  [[ $seed != none ]] && args+=(--phase-seed $seed)
  echo "=== $name $(date +%T)"
  $PY $B2/exact_cegar4x11.py $args > $dir/cegar.log 2>&1
  tail -1 $dir/cegar.log
  $PY $B2/final_check.py $dir/state.json --proof --out $dir/proof --name P4B11_$name --cert-dir $dir/certificates > $dir/final_check.log 2>&1
  tail -1 $dir/final_check.log
done
echo "=== done $(date +%T)"
