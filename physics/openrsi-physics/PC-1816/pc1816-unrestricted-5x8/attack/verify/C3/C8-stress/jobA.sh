#!/bin/zsh
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/C3/C8-stress/
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B run_subset.py 'gauss13_18:S5' 40 2 I out/gauss13_18_40_s2.json
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B run_subset.py 'eis21_23:S5' 40 1 W out/eis21_23_40_s1_W.json
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B run_subset.py 'gauss13_18:S5' 40 1 I out/gauss13_18_40_s1.json
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B run_subset.py 'mubF6_s4:000|001|002|004' 40 1 I out/mubF6_s4_000-001-002-004_40_s1.json
echo JOBA_DONE
