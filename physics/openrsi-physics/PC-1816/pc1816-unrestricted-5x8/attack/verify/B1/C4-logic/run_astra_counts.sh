#!/bin/bash
# Re-run Astra's check_metric_power_cores.py in the four modes and save JSON outputs.
OUT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C4-logic
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/followup || exit 1
run() {
  tag=$1; shift
  s=$(date +%s)
  python3 -B check_metric_power_cores.py "$@" --details > "$OUT/astra_$tag.json" 2> "$OUT/astra_$tag.err"
  rc=$?
  e=$(date +%s)
  echo "$tag rc=$rc secs=$((e-s)) args: $*"
  python3 -c "import json; d=json.load(open('$OUT/astra_$tag.json')); print('  settings',d['settings'],'distinct',d['assume_all_rays_distinct'],'cores',d['saved_cores'],'excluded',d['excluded_count'],d['excluded_indices_zero_based'])"
}
run P4_distinct 4 ../nonmax/results/cegar_P4B11_state.json
run P4_coinc 4 ../nonmax/results/cegar_P4B11_state.json --allow-coincident
run P5_distinct 5 ../nonmax/results/cegar_B8_state.json
run P5_coinc 5 ../nonmax/results/cegar_B8_state.json --allow-coincident
