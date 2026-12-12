#!/usr/bin/env python3
"""Independent W classification of the 72 configurations (NUMERICAL).
For each: max lambda_min over W, and the 16 Gell-Mann support values (both signs),
saving the support maximisers (extreme points of W) for adversarial cover checks."""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
from mylib import Cfg, hv
from wmodel import WModel, gellmann

HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    todo = json.load(open(os.path.join(HERE, 'todo72.json')))
    out = os.path.join(HERE, 'classify72.jsonl')
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line); done.add((r['lib'], tuple(r['idx'])))
    L = gellmann()
    for e in todo:
        key = (e['lib'], tuple(e['idx']))
        if key in done:
            continue
        t0 = time.time()
        c = Cfg(e['lib'], e['idx'])
        wt = WModel(c, with_t=True)
        st, lmin, Gl = wt.max_lmin()
        rec = {'lib': e['lib'], 'idx': e['idx'], 'track_W': e['W'], 'lmin_status': st, 'max_lmin': lmin,
               'G_lmin': None if Gl is None else [[ [z.real, z.imag] for z in row] for row in Gl]}
        if lmin is not None:
            wm = WModel(c)
            sups, pts, sts = [], [], []
            for D in L:
                for sgn in (1, -1):
                    s, v, G = wm.support(sgn * D)
                    sts.append(s); sups.append(v)
                    pts.append(None if G is None else [[ [z.real, z.imag] for z in row] for row in G])
            rec['supports'] = sups
            rec['support_status'] = sts
            rec['support_points'] = pts
            rec['max_support'] = max(abs(v) for v in sups if v is not None)
        rec['time'] = round(time.time() - t0, 1)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(key, rec.get('max_lmin'), rec.get('max_support'), rec['time'], flush=True)

if __name__ == '__main__':
    main()
