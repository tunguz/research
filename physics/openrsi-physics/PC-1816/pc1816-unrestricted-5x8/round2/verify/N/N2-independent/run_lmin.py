#!/usr/bin/env python3
"""Fast pass: max lambda_min over W (own W model) for every configuration of the 72
not yet in classify72.jsonl.  I/3 in W  <=>  max lambda_min = 1/3.  NUMERICAL."""
import os, json, time
import numpy as np
from mylib import Cfg
from wmodel import WModel

HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    todo = json.load(open(os.path.join(HERE, 'todo72.json')))
    have = set()
    for fn in ('classify72.jsonl', 'lmin72.jsonl'):
        p = os.path.join(HERE, fn)
        if os.path.exists(p):
            for line in open(p):
                r = json.loads(line); have.add((r['lib'], tuple(r['idx'])))
    for e in todo:
        key = (e['lib'], tuple(e['idx']))
        if key in have:
            continue
        t0 = time.time()
        c = Cfg(e['lib'], e['idx'])
        st, lmin, G = WModel(c, with_t=True).max_lmin()
        rec = {'lib': e['lib'], 'idx': e['idx'], 'track_W': e['W'], 'lmin_status': st, 'max_lmin': lmin,
               'time': round(time.time() - t0, 1)}
        with open(os.path.join(HERE, 'lmin72.jsonl'), 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(key, st, lmin, rec['time'], flush=True)

if __name__ == '__main__':
    main()
