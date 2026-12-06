#!/usr/bin/env python3
"""Summarise results/povm_cg_near.jsonl (incremental POVM batch output)."""
import json, os
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__))
rows = []
for f in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
    p = os.path.join(here, 'results', f)
    if os.path.exists(p):
        rows += [json.loads(l) for l in open(p)]
print(len(rows), 'done; by library', dict(Counter(r[0] for r in rows)))
v = sorted((r[2], r[0], r[1]) for r in rows if r[2] is not None)
print('smallest fractional POVM covers:', [(round(a, 3), b, c) for a, b, c in v[:8]])
print('fractional POVM cover <= 8:', sum(1 for a, _, _ in v if a <= 8 + 1e-6))
print('flagged:', [r[:4] for r in rows if r[3]])
print('errors:', dict(Counter((r[5] or '')[:40] for r in rows if r[5])))
