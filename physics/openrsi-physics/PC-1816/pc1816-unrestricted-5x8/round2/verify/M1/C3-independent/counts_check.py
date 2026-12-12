#!/usr/bin/env python3
"""Verifier C3: recount the loop statistics claimed by track M1 from its state file and loop logs
(read-only).  Writes counts_check.json."""
import collections
import json
import os
import re

import numpy as np

TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
OUT = os.path.dirname(os.path.abspath(__file__))
st = json.load(open(os.path.join(TRACK, 'state_5x8_final.json')))
R = st['rounds']
per = [len(r['candidates']) for r in R]
ngroups = [max(len(c['groups']) for c in r['candidates']) for r in R]
numtests, costs, status = collections.Counter(), [], collections.Counter()
for r in R:
    for c in r['candidates']:
        status[c['status']] += 1
        for a in c['attempts']:
            if isinstance(a, list) and a and a[0] == 'numerical test of candidate':
                numtests[str(a[1])] += 1
                costs.append(float(a[2]))
logs = {}
loop_seconds = 0
for f in ['loop_5x8_part1.log', 'loop_5x8_part2.log', 'loop_5x8_part3.log', 'loop_5x5.log']:
    txt = open(os.path.join(TRACK, 'logs', f)).read()
    rounds = re.findall(r'round (\d+) done in', txt)
    last = re.findall(r"\[\s*(\d+)s\] round \d+ done in [\d.]+s; .*stats (\{.*\})", txt)
    recheck = len(re.findall(r'realizable on recheck', txt))
    games = len(re.findall(r'GAME', txt))
    secs = int(last[-1][0]) if last else None
    loop_seconds += secs or 0
    logs[f] = {'rounds_done': len(rounds), 'first_round': int(rounds[0]) if rounds else None,
               'last_round': int(rounds[-1]) if rounds else None, 'final_stats': last[-1][1] if last else None,
               'loop_seconds': secs, 'core_realizable_on_recheck_events': recheck, 'GAME_mentions': games}
out = {
    'rounds': len(R), 'candidates_total': sum(per), 'candidates_rounds_0_27': sum(per[:28]),
    'candidates_rounds_28_55': sum(per[28:]), 'max_groups_rounds_0_27': max(ngroups[:28]),
    'max_groups_rounds_28_55': max(ngroups[28:]), 'candidate_status': dict(status),
    'candidate_numerical_test_outcomes': dict(numtests),
    'candidate_best_cost_min': min(costs), 'candidate_best_cost_median': float(np.median(costs)),
    'realizable_list_len': len(st['realizable']), 'exact_cores': len(st['cores']),
    'provisional_total': len(st['provisional']),
    'provisional_superseded': sum(1 for p in st['provisional'] if p.get('superseded_by_exact') is not None),
    'logs': logs, 'loop_seconds_sum': loop_seconds, 'loop_minutes_sum': round(loop_seconds / 60, 1),
    'real3_tanh_box_note': 'real3: G = diag(1, e^s1, e^s2), s = SMAX*tanh(t), SMAX = 7 (m1util.SMAX_NUM); any G '
                           'with g_max/g_min <= 676 < e^7 = 1096.6 is, after scaling g_1 = 1, inside the open box',
}
json.dump(out, open(os.path.join(OUT, 'counts_check.json'), 'w'), indent=1)
print(json.dumps(out, indent=1))
