#!/bin/zsh
# C5-logic r2: re-check the four replicate DRAT proofs with a fresh compile of drup_check.c (sequential).
HERE=${0:A:h}
R=$HERE/../../../../exact/cegar4x11/runs
for n in rep_glucose4_snone rep_cadical195_s1 rep_maplechrono_s2 rep_minisat22_s3; do
  echo "=== $n $(date +%T)"
  shasum -a 256 $R/$n/proof/P4B11_$n.cnf.gz $R/$n/proof/P4B11_$n.drat.gz
  $HERE/drup_check_r2 $R/$n/proof/P4B11_$n.cnf.gz $R/$n/proof/P4B11_$n.drat.gz; echo "exit $?"
done
echo "=== done $(date +%T)"
