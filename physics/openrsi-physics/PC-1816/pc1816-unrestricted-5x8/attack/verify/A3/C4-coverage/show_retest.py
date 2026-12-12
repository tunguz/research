#!/usr/bin/env python3
"""Print a one-line summary per re-tested core from retest_*.log files given as arguments."""
import json
import sys

for f in sys.argv[1:]:
    print('==', f)
    for line in open(f):
        line = line.strip()
        if not line.startswith('{'):
            print(line)
            continue
        r = json.loads(line)
        lr = r['loop_residual2']
        print(r['spec'], r['loop_kind'], 'REALIZED' if r['ok_closed'] else 'not-realized',
              'best %.2e' % r['best_residual2'], 'loop %s' % ('%.2e' % lr if lr else None), r['active'],
              'slack %.1e' % r['triangle_slack'], 'open %.2e' % r['open_best_residual2'],
              'starts', r['starts_used'], 't %.0f' % r['time_s'], 'distinct_cert', r['distinct_cert'],
              'raydist', r['min_ray_distance_across_settings'])
