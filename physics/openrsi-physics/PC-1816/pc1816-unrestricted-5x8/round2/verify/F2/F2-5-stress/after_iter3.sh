#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 RAYON_NUM_THREADS=1
D=/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-stress
cd $D
until grep -q '"iter": 3' repro/logs/piece_whole_multi.log; do sleep 2; done
# wait for the checkpoint written after iteration 3
until [ repro/data/ckpt_whole_multi.json -nt repro/logs/piece_whole_multi.log ] ; do sleep 1; done
sleep 2
cp repro/data/ckpt_whole_multi.json results/ckpt_whole_multi_iter3.json
pkill -f "run_piece.py whole_multi"
echo "copied ckpt and stopped rerun at $(date)"
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python check_mu.py whole_multi_iter3 results/ckpt_whole_multi_iter3.json none /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform/data/wcuts_exact_c1_float.json 1.3184667624395994 > logs/check_whole_multi_iter3.log 2>&1
echo "independent pricing finished at $(date)"
