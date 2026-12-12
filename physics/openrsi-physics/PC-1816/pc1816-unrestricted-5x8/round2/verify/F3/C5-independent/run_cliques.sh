#!/bin/bash
# two at a time (CPU cap 2)
PY=/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F3/C5-independent
run2 () {
  $PY -B clique_any.py "$1" "$2" 3 "$5" > "clq_$(echo $1 | tr ':|' '_-')_$2.log" 2>&1 &
  $PY -B clique_any.py "$3" "$4" 3 "$5" > "clq_$(echo $3 | tr ':|' '_-')_$4.log" 2>&1 &
  wait
}
run2 'mubF6_s6:000|001|002|004|010|013' D150_t0.10 'mubF6_s6:000|001|002|010|011|015' D210_t0.20 80
run2 'mubF6_s6:000|001|002|003|010|014' I3 'mubF6_s6:000|001|002|004|010|013' I3 80
run2 'mubF6_s6:000|001|002|004|010|011' I3 'mubF6_s6:000|001|002|003|004|011' I3 80
echo ALLDONE
