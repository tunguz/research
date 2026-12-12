#!/bin/zsh
# Reproduction of the track's own commands (claim C5), run from the track folder, logs written here.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
OUT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M2/C5-independent
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident
echo "== enc_test P4 1000 seed 21 $(date)"
/usr/bin/time -p $PY enc_test.py --P 4 --samples 1000 --seed 21 --out $OUT/repro_enc_test_P4.json
echo "== equiv_c0 P4 B11 200 seed 4 $(date)"
/usr/bin/time -p $PY equiv_c0.py --P 4 --B 11 --samples 200 --seed 4 --out $OUT/repro_equiv_c0_P4.json
echo "== mutation_test 800 seed 3 $(date)"
/usr/bin/time -p $PY mutation_test.py certs/P4B11_fresh lib/P5_certs_v2 certs/P3B200 --trials 800 --seed 3
echo "== done $(date)"
