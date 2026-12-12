#!/usr/bin/env python3
"""Retry robust column generation (--sym --multi --lincuts --check) for every
non-empty-W configuration (not W = {I/3}) without a settled robust result.
Several workers may run this concurrently (lock files).  Usage:
retry_queue.py seconds_each"""
import glob
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable


def settled_keys():
    keys = set()
    for fn in glob.glob(os.path.join(HERE, 'results', 'robust_*.json')) + glob.glob(os.path.join(HERE, 'results', 'check_*.json')):
        d = json.load(open(fn))
        if d.get('settled'):
            keys.add((d['lib'], tuple(d['idx'])))
    for fn in glob.glob(os.path.join(HERE, 'results', 'robsub_*.json')):
        d = json.load(open(fn))
        if d.get('settled'):
            keys.add((d['lib'], tuple(d['idx'])))
    for l in open(os.path.join(HERE, 'results', 'wcover.jsonl')):
        r = json.loads(l)
        if (r.get('robust') or {}).get('lb_all_W', 0) > r['T'] + 1e-6:
            keys.add((r['lib'], tuple(r['idx'])))
    return keys


def main():
    secs = sys.argv[1] if len(sys.argv) > 1 else '900'
    cls = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'classify.jsonl'))]
    todo = [r for r in cls if r['W'] in ('larger', 'nonempty-without-I')]
    for r in todo:
        key = (r['lib'], tuple(r['idx']))
        if key in settled_keys():
            continue
        tag = '%s_%s_sym_multi_lin' % (r['lib'], '-'.join(map(str, r['idx'])))
        lock = os.path.join(HERE, 'logs', 'retry_%s.lock' % tag)
        if os.path.exists(lock):
            continue
        # skip configurations a first-pass worker is still running
        first = os.path.join(HERE, 'logs', 'robust_%s_%s_sym.lock' % (r['lib'], '-'.join(map(str, r['idx']))))
        res1 = os.path.join(HERE, 'results', 'robust_%s_%s_sym.json' % (r['lib'], '-'.join(map(str, r['idx']))))
        if os.path.exists(first) and not os.path.exists(res1):
            continue
        open(lock, 'w').write(str(os.getpid()))
        print('retry', key, flush=True)
        subprocess.run([PY, os.path.join(HERE, 'robust_cg.py'), r['lib'], ','.join(map(str, r['idx'])), secs,
                        '--sym', '--multi', '--lincuts', '--check'])


if __name__ == '__main__':
    main()
