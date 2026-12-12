#!/usr/bin/env python3
"""Summarise part B (adversarial) per rule, split by condition (i) s1 < s2 + s3."""
import json, glob, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
runs = []
for p in sorted(glob.glob(os.path.join(HERE, 'partB_*.json'))):
    runs += json.load(open(p))['runs']
mx = collections.defaultdict(lambda: (-1, None))
for r in runs:
    s1, s2, s3 = r['s']
    key = (r['rule'], 'inside(i)' if s1 < s2 + s3 else 'outside/boundary(i)')
    if r['ratio_nG96'] > mx[key][0]:
        mx[key] = (r['ratio_nG96'], r['s'], r['K'], r['start'])
for k in sorted(mx):
    print(k, mx[k])
print('runs', len(runs), 'max overall', max(r['ratio_nG96'] for r in runs))
print('runs with ratio > 1 + 1e-12:', [(r['rule'], r['s'], r['ratio_nG96'], r['ratio_nG48']) for r in runs if r['ratio_nG96'] > 1 + 1e-12])
