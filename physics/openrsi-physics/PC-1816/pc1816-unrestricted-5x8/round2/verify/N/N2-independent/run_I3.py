#!/usr/bin/env python3
"""Own column generation at G = I (trace normalised) for the 16 W={I/3} configurations.
Farley bound sum(mu)/max(1,U) with U from a complete DFS pricing (own code). NUMERICAL."""
import os, sys, json, time
import numpy as np
from mylib import Cfg, PointOracle, column_generation

HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 240
    todo = [d for d in json.load(open(os.path.join(HERE, 'todo72.json'))) if d['W'] == 'I3']
    # unresolved orbit last
    todo.sort(key=lambda d: (d['I3cover'] > 40, len(d['idx'])))
    out = os.path.join(HERE, 'cover_I3.jsonl')
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line); done.add((r['lib'], tuple(r['idx'])))
    log = open(os.path.join(HERE, 'cover_I3_detail.log'), 'a')
    for d in todo:
        key = (d['lib'], tuple(d['idx']))
        if key in done:
            continue
        c = Cfg(d['lib'], d['idx'])
        o = PointOracle(c, np.eye(3))
        print('#', key, file=log, flush=True)
        r = column_generation(o, seconds=secs, price_seconds=min(150, secs), log=log)
        rec = {k: v for k, v in r.items() if not k.startswith('_')}
        rec.update({'lib': d['lib'], 'idx': d['idx'], 'T': d['T'], 'track_cover_I': d['I3cover']})
        # exact-pricing lower bound must exceed T
        rec['lb_gt_T'] = bool(rec.get('best_lb', 0) > d['T'] + 1e-6)
        with open(out, 'a') as f:
            f.write(json.dumps(rec, default=float) + '\n')
        print(key, rec.get('converged'), rec.get('lp_upper'), rec.get('best_lb'), rec.get('time'), flush=True)

if __name__ == '__main__':
    main()
