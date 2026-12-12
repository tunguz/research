#!/bin/zsh
# Reproduction of the track's P=5 test commands (seeds not recorded by the track; several seeds used here)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
OUT=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/M2/C5-independent
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident
for s in 22 23; do echo "== enc_test P5 40 seed $s $(date)"; $PY enc_test.py --P 5 --samples 40 --seed $s --out $OUT/repro_enc_test_P5_seed$s.json; done
for s in 4 5; do echo "== equiv_c0 P5 B8 100 seed $s $(date)"; $PY equiv_c0.py --P 5 --B 8 --samples 100 --seed $s --out $OUT/repro_equiv_c0_P5_seed$s.json; done
echo "== mutation_test branch certs (now 1093) 400 seed 3 $(date)"; $PY mutation_test.py certs/P5B8_branchC --trials 400 --seed 3
echo "== done $(date)"
