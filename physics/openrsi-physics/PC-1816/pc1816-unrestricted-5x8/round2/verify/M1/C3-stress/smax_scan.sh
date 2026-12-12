#!/bin/zsh
# SMAX scan (numerical): floor of the best residual of the lowest-residual provisional cores as the
# G box grows; ln(676) = 6.516 is the bound of the admissible region (g_max/g_min <= 676) for 5x8.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
for S in 5 6.516 9 12; do
  $PY num_stress.py --which prov:64,147 --starts 8 --nfev 3000 --smax $S --out smax_scan.json
done
