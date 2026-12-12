#!/usr/bin/env python3
"""Build a CG job list from an ext6_<lib>.jsonl file, sorted by the
conservative projective LP (smallest first), optionally capped."""
import json
import sys

src, dst = sys.argv[1], sys.argv[2]
cap = int(sys.argv[3]) if len(sys.argv) > 3 else 0
rows = [json.loads(l) for l in open(src) if l.strip()]
rows = [r for r in rows if 'lp_cons' in r]
rows.sort(key=lambda r: r['lp_cons'])
if cap:
    rows = rows[:cap]
json.dump([[r['lib'], r['idx']] for r in rows], open(dst, 'w'))
print(len(rows), 'jobs; lp range', rows[0]['lp_cons'] if rows else None, rows[-1]['lp_cons'] if rows else None)
