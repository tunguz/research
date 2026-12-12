#!/bin/zsh
cd /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/C3/C8-stress/
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B run_farley.py 'mubF6_s5:000|001|002|003|004' 3000 80 12 out/farley_s5_000-001-002-003-004.json
/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python -B run_farley.py 'mubF6_s5:000|001|002|004|011' 20000 22 4 out/farley_s5_000-001-002-004-011.json
echo JOBB_DONE
