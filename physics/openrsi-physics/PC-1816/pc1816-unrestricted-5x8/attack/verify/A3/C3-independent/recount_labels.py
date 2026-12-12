#!/usr/bin/env python3
"""Recount the exact / exact_coincident labels of the track's 284 exact cores with Astra's
find_obstruction (followup/check_metric_power_cores.py, imported read-only, power limit 6),
once with distinct rays assumed and once with coincident rays allowed."""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction  # noqa: E402

if __name__ == '__main__':
    st = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')))
    out = {'mismatch_distinct': [], 'mismatch_coincident': [], 'n_exact': 0, 'n_dist_needed': 0,
           'n_survive_coincident': 0}
    t0 = time.time()
    for k, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
        if inf['kind'] != 'exact':
            continue
        out['n_exact'] += 1
        d = find_obstruction(5, C, 6, True)
        c = find_obstruction(5, C, 6, False)
        if d is None:
            out['mismatch_distinct'].append(k)
        if (c is not None) != bool(inf['exact_coincident']):
            out['mismatch_coincident'].append(k)
        if c is None:
            out['n_dist_needed'] += 1
        else:
            out['n_survive_coincident'] += 1
    out['time_s'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'results/recount_labels.json'), 'w'), indent=1)
    print(out)
