#!/usr/bin/env python3
"""Run robust_cg.py (lazy word cuts) sequentially on every configuration with
non-empty W != {I/3} whose single-round robust bound in results/wcover.jsonl
does not exceed T(m) (or is missing).  Usage: robust_queue.py [seconds_each]"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable


def main():
    secs = sys.argv[1] if len(sys.argv) > 1 else '480'
    shard, nshard = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 1)
    cls = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'classify.jsonl'))]
    cov = {}
    if os.path.exists(os.path.join(HERE, 'results', 'wcover.jsonl')):
        for l in open(os.path.join(HERE, 'results', 'wcover.jsonl')):
            r = json.loads(l)
            cov[(r['lib'], tuple(r['idx']))] = r
    todo = []
    for r in cls:
        if r['W'] in ('empty', 'I3'):
            continue
        key = (r['lib'], tuple(r['idx']))
        T = 44 // r['m']
        c = cov.get(key)
        if c is None:
            continue
        if (c.get('robust') or {}).get('lb_all_W', 0) > T + 1e-6:
            continue
        tag = '%s_%s' % (r['lib'], '-'.join(map(str, r['idx'])))
        done = False
        for fn in (os.path.join(HERE, 'results', 'robust_%s.json' % tag), os.path.join(HERE, 'results', 'robust_%s_sym.json' % tag)):
            if os.path.exists(fn) and json.load(open(fn)).get('settled'):
                done = True
        if os.path.exists(os.path.join(HERE, 'results', 'robust_%s_sym.json' % tag)):
            done = True
        if done:
            continue
        todo.append(r)
    # order: five-basis first, then by I-cover recorded in wcover (centre lb), then shard
    def key(r):
        c = cov.get((r['lib'], tuple(r['idx'])))
        return (r['m'], c['covers'][0]['lb'] if c else 99)
    todo.sort(key=key)
    todo = todo[shard::nshard]
    print('robust queue', len(todo), [(r['lib'], r['idx']) for r in todo], flush=True)
    for r in todo:
        subprocess.run([PY, os.path.join(HERE, 'robust_cg.py'), r['lib'], ','.join(map(str, r['idx'])), secs, '--sym'])


if __name__ == '__main__':
    main()
