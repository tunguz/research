#!/bin/zsh
# C5 verifier: B2's cnf_audit.py (independent orbit recomputation) on the ORIGINAL replicate CNFs.
export PYTHONDONTWRITEBYTECODE=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
for n in rep_glucose4_snone rep_cadical195_s1 rep_maplechrono_s2 rep_minisat22_s3; do
  echo "== $n $(date +%T)"
  $PY /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11/cnf_audit.py /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11/runs/$n/state.json /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11/runs/$n/proof/P4B11_$n.cnf.gz; echo "exit $?"
done
echo "== done $(date +%T)"
