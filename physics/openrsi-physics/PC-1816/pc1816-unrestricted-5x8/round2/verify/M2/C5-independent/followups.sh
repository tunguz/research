#!/bin/zsh
# verifier C5 follow-ups (one process at a time)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M2/C5-independent
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
echo "== track sampler path coverage (instrumented copy, seed 21, 1000 samples) $(date)"
$PY track_enc_test_copy_instrumented.py --P 4 --samples 1000 --seed 21 --out track_enc_dw_coverage.json
echo "== my semantics vs cmodel.Config P4 $(date)"
$PY sem_vs_config.py --P 4 --n 400 --seed 5 --out sem_vs_config_P4.json
echo "== my semantics vs cmodel.Config P5 $(date)"
$PY sem_vs_config.py --P 5 --n 80 --seed 6 --out sem_vs_config_P5.json
echo "== noQ6 probe P4 $(date)"
$PY noq6_probe.py --P 4 --n 150 --seed 3 --out noq6_probe_P4.json
echo "== done $(date)"
