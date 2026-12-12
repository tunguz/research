#!/bin/bash
for nm in 'mubF6_s5:000|001|002|004|011' 'mubF6_s5:000|001|002|003|004' 'mubF6_s5:000|001|002|010|013' 'mubF6_s5:000|001|003|012|015'; do
  tag=$(echo "$nm" | tr ':|' '__')
  timeout 420 /private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python cg_full.py /Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/cfg_queue1.json "$nm" I out/cg_${tag}_I_full.json --node-limit 400000 > logs/cg_${tag}.log 2>&1
done
