#!/usr/bin/env python3
"""Run wext.py (W extent by cutting planes) for every class whose W is
nonempty in the scan (alive at I, or dead at I with W nonempty).
Usage: wext_batch.py PART NPARTS"""
import json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
part, nparts = int(sys.argv[1]), int(sys.argv[2])
recs = {}
for p in (0, 1):
    for l in open(os.path.join(HERE, 'data', 'scan_%d.jsonl' % p)):
        r = json.loads(l); recs[r['class']] = r
classes = {c['class']: c for c in json.load(open(os.path.join(HERE, 'data', 'z6c_classes.json')))}
todo = [k for k, r in recs.items() if r.get('alive_at_I') or r.get('W_cut', {}).get('W') == 'nonempty']
todo = [k for k in sorted(todo) if k != 161][part::nparts]
for k in todo:
    c = classes[k]
    tag = 'c%03d' % k
    if os.path.exists(os.path.join(HERE, 'data', 'wext_%s.json' % tag)):
        continue
    a, b = c['gen']
    out = subprocess.run([PY, '-B', os.path.join(HERE, 'wext.py'), str(c['seed']), str(a), str(b), '--tag', tag],
                         capture_output=True, text=True)
    print(k, c['rep'], out.stdout.strip()[-400:], out.stderr.strip()[-300:], flush=True)
