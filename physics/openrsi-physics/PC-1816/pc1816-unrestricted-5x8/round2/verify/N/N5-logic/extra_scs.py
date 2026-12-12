#!/usr/bin/env python3
"""SCS cross-check (same job as my_crosscheck_scs.py) on the two non-empty-W
configurations the track did not sample: e57 [1,2,10,13,16,19] (W = {I/3}) and
e57 [1,4,11,12,16,17] (W non-empty without I/3).  NUMERICAL."""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import my_crosscheck_scs as M  # noqa: E402
TRACK = M.TRACK
want = {('e57', (1, 2, 10, 13, 16, 19)), ('e57', (1, 4, 11, 12, 16, 17))}
recs = [r for r in map(json.loads, open(os.path.join(TRACK, 'results', 'classify.jsonl'))) if (r['lib'], tuple(r['idx'])) in want]
with open(os.path.join(M.OUT, 'results', 'scs_extra.jsonl'), 'w') as f:
    for r in recs:
        o = M.job(r, 'extra')
        o['clarabel_max_abs_support'] = r.get('max_abs_support')
        f.write(json.dumps(o) + '\n')
        print(json.dumps({k: v for k, v in o.items() if k != 'scs_supports'}), flush=True)
