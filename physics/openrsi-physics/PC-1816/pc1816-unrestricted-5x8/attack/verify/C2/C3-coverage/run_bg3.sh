#!/bin/bash
# Lane B (1 proc): SCS solver cross-check: full run on [0,10,11,12,13] (claimed 19),
# then stop-at-8 runs on the next two weakest E57 orbits.
cd "$(dirname "$0")"
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
S=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors
echo "start scs full $(date)"
$PY $S/cg_crosscheck.py jobs_scs_full.json --out scs_full.jsonl --solver SCS --procs 1 > scs_full.log 2>&1
echo "start scs stop8 $(date)"
$PY $S/cg_crosscheck.py jobs_scs_stop8.json --out scs_stop8.jsonl --solver SCS --stop-lb 8.0 --procs 1 > scs_stop8.log 2>&1
echo "done scs $(date)"
