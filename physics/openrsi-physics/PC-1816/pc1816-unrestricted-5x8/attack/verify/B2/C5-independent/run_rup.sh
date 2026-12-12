#!/bin/bash
# Two lanes (CPU cap 2): independent RUP check of the four replicate CNF/DRAT pairs.
R=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11/runs
H=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B2/C5-independent
lane() {
  for n in "$@"; do
    s=$(date +%s)
    $H/rupcheck $R/$n/proof/P4B11_$n.cnf.gz $R/$n/proof/P4B11_$n.drat.gz > $H/logs/rup_$n.log 2>&1
    echo "exit=$? wall=$(( $(date +%s) - s ))s" >> $H/logs/rup_$n.log
  done
}
lane rep_cadical195_s1 rep_glucose4_snone &
lane rep_maplechrono_s2 rep_minisat22_s3 &
wait
echo done > $H/logs/rup_all.done
