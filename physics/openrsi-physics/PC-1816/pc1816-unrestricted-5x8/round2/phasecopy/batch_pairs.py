#!/usr/bin/env python3
"""Drivers: pairsI (do_pairs.py --mode I) for every class alive at I, and
wpoints.py for every class with a wext file.  Usage:
  batch_pairs.py I            # all classes alive at I (except the target)
  batch_pairs.py P PART NPARTS [--want N]   # wpoints for classes with data/wext_cNNN.json"""
import json, os, subprocess, sys, glob
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
classes = {c['class']: c for c in json.load(open(os.path.join(HERE, 'data', 'z6c_classes.json')))}
recs = {}
for p in (0, 1):
    for l in open(os.path.join(HERE, 'data', 'scan_%d.jsonl' % p)):
        r = json.loads(l); recs[r['class']] = r
mode = sys.argv[1]
if mode == 'I':
    for k in sorted(k for k, r in recs.items() if r.get('alive_at_I') and k != 161):
        c = classes[k]; a, b = c['gen']; tag = 'c%03d' % k
        if os.path.exists(os.path.join(HERE, 'certs', 'pairsI_%s.json' % tag)):
            continue
        out = subprocess.run([PY, '-B', os.path.join(HERE, 'do_pairs.py'), str(c['seed']), str(a), str(b), '--mode', 'I',
                              '--target', '7', '--extra', '5', '--tag', tag, '--minutes', '4'], capture_output=True, text=True)
        print(k, c['rep'], out.stdout.strip().splitlines()[-1] if out.stdout.strip() else out.stderr[-300:], flush=True)
else:
    part, nparts = int(sys.argv[2]), int(sys.argv[3])
    want = sys.argv[sys.argv.index('--want') + 1] if '--want' in sys.argv else '8'
    order = sys.argv[sys.argv.index('--order') + 1].split(',') if '--order' in sys.argv else None
    tags = sorted(os.path.basename(f)[5:-5] for f in glob.glob(os.path.join(HERE, 'data', 'wext_c*.json')))
    if order:
        tags = [t for t in order if t in tags] + [t for t in tags if t not in order]
    for tag in tags[part::nparts]:
        if os.path.exists(os.path.join(HERE, 'certs', 'pointsG_%s.json' % tag)):
            continue
        k = int(tag[1:]); c = classes[k]; a, b = c['gen']
        out = subprocess.run([PY, '-B', os.path.join(HERE, 'wpoints.py'), str(c['seed']), str(a), str(b), '--tag', tag,
                              '--want', want], capture_output=True, text=True)
        open(os.path.join(HERE, 'logs', 'wpoints_%s.out' % tag), 'w').write(out.stdout + out.stderr[-2000:])
        print(k, c['rep'], out.stdout.strip().splitlines()[-1] if out.stdout.strip() else out.stderr[-300:], flush=True)
