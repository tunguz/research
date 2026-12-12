#!/usr/bin/env python3
"""Empirical test of the monotonicity of find_obstruction in the edge set (C2 audit), plus
find_obstruction itself at larger power limits on the numerical cores.

  (a) every exact core plus 1..6 random extra cross-setting edges must stay obstructed;
  (b) every numerical core minus 1..3 random edges must stay unobstructed (L = 6);
  (c) numerical cores at L = 6, 9, 12 with find_obstruction (distinct rays).
"""
import json
import random
import sys
from itertools import combinations

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/followup')
from check_metric_power_cores import find_obstruction  # noqa: E402

st = json.load(open(sys.argv[1]))
cores, info = st['cores'], st['core_info']
V = [(x, i) for x in range(5) for i in range(3)]
cross = [(u, v) for u, v in combinations(V, 2) if u[0] != v[0]]
rnd = random.Random(2026)
viol_a = viol_b = tests_a = tests_b = 0
for C, I in zip(cores, info):
    es = {tuple(sorted((tuple(u), tuple(v)))) for u, v in C}
    if I['kind'] == 'exact':
        for _ in range(5):
            extra = rnd.sample([e for e in cross if e not in es], rnd.randint(1, 6))
            tests_a += 1
            if find_obstruction(5, [list(map(list, e)) for e in es] + [list(map(list, e)) for e in extra], 6, True) is None:
                viol_a += 1
    else:
        for _ in range(5):
            k = min(len(C) - 1, rnd.randint(1, 3))
            sub = rnd.sample(C, len(C) - k)
            tests_b += 1
            if find_obstruction(5, sub, 6, True) is not None:
                viol_b += 1
num = [C for C, I in zip(cores, info) if I['kind'] != 'exact']
hi = {L: sum(find_obstruction(5, C, L, True) is not None for C in num) for L in (6, 9, 12)}
res = {'superset_tests_on_exact': tests_a, 'superset_lost_obstruction': viol_a,
       'subset_tests_on_numerical': tests_b, 'subset_gained_obstruction': viol_b,
       'numerical_cores_certified_by_find_obstruction_at_L': hi, 'n_numerical': len(num)}
print(json.dumps(res, indent=1))
json.dump(res, open(sys.argv[2], 'w'), indent=1)
