#!/bin/zsh
# second CPU: waits for the repro job, then runs replayA, tight_check, multi_stress, adv larges3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/K/K4-stress
until grep -q DONE repro/logs/recheck_A.log 2>/dev/null; do sleep 2; done
$PY -B -W ignore replayA.py > logs/replayA.log 2>&1; echo "EXIT replayA $?" >> logs/chain2.log
$PY -B -W ignore tight_check.py > logs/tight_check.log 2>&1; echo "EXIT tight $?" >> logs/chain2.log
$PY -B -W ignore multi_stress.py 60 > logs/multi_stress.log 2>&1; echo "EXIT multi $?" >> logs/chain2.log
$PY -B -W ignore adv_search.py larges3 540 > logs/adv_larges3.log 2>&1; echo "EXIT larges3 $?" >> logs/chain2.log
echo CHAIN2_DONE >> logs/chain2.log
