#!/bin/zsh
# Track M1 wrap-up of the 5-setting run (single process at a time).
#  1. promote provisional cores certified offline (exact_loop.py resume logic, no new rounds);
#  2. re-solve the EXACT 5x8 formula (base + lex + closure + certified cores, full/lazy images) and the
#     CONDITIONAL one (plus every provisional block);
#  3. check every certificate with B1's standalone checker (matched against the saved cores);
#  4. write results.json.
set -eu
HERE=${0:A:h}
PY=${PY:-/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd $HERE
CK=../../../attack/exact/certify/check_certificates.py
echo "== 1. promotion"
$PY exact_loop.py --P 5 --B 5 --distinct --allow-distinct --skip-engine --workers 1 --per-round 1 \
    --state state_ladder.json --time-limit 1 | grep -v worker | tail -3
$PY - <<'EOF'
import json
st = json.load(open('state_ladder.json'))
st['B'] = 8
json.dump(st, open('state_5x8_final.json', 'w'))
json.dump({'cores': [p['blocked'] for p in st['provisional']]}, open('prov_cores.json', 'w'))
print('cores', len(st['cores']), 'provisional', len(st['provisional']),
      'superseded', sum(1 for p in st['provisional'] if p.get('superseded_by_exact') is not None))
EOF
echo "== 2a. exact 5x8 formula"
$PY final_check.py state_5x8_final.json --out proof --name P5B8_M1 | tail -2
echo "== 2b. conditional 5x8 formula (all provisional blocks added)"
$PY final_check.py state_5x8_final.json --out proof --name P5B8_M1_cond --with-provisional all | tail -2
echo "== 3. certificates"
$PY $CK certificates --cores M1=state_5x8_final.json | tail -1
$PY $CK certificates/prov_certs --cores MP=prov_cores.json | tail -1
echo "== 4. results.json"
$PY make_results.py > /dev/null && echo written
