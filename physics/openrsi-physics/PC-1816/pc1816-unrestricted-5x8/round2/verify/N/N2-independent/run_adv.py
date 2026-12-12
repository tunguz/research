#!/usr/bin/env python3
"""Adversarial point checks for the 56 configurations with W larger than {I/3}:
own column generation at extreme points of W (support maximisers from my own
W model, classify72.jsonl) and at the max-lambda_min point.  Any point of W with
a fractional cover below the track's robust bound would contradict that bound;
a cover <= T would be a candidate.  NUMERICAL."""
import os, sys, json, time
import numpy as np
from mylib import Cfg, PointOracle, DistOracle, column_generation

HERE = os.path.dirname(os.path.abspath(__file__))

def load_cls():
    d = {}
    p = os.path.join(HERE, 'classify72.jsonl')
    if os.path.exists(p):
        for line in open(p):
            r = json.loads(line); d[(r['lib'], tuple(r['idx']))] = r
    return d

def tomat(P):
    return np.array([[complex(*z) for z in row] for row in P])

def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 20
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    todo = [d for d in json.load(open(os.path.join(HERE, 'todo72.json'))) if d['W'] not in ('I3', 'nonempty-without-I')][lo:hi]
    out = os.path.join(HERE, "adv_points_dist.jsonl")
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line); done.add((r['lib'], tuple(r['idx']), r['point']))
    log = open(os.path.join(HERE, 'adv_detail.log'), 'a')
    for d in todo:
        key = (d['lib'], tuple(d['idx']))
        while True:
            cls = load_cls()
            if key in cls:
                break
            time.sleep(5)
        r = cls[key]
        if r.get('max_lmin') is None:
            continue
        c = Cfg(d['lib'], d['idx'])
        pts = [('lmin', np.eye(3) / 3 if r['max_lmin'] > 1 / 3 - 1e-6 else tomat(r['G_lmin']))]
        for k, P in enumerate(r['support_points']):
            if P is None:
                continue
            G = tomat(P)
            if any(np.linalg.norm(G - Q) < 1e-4 for _, Q in pts):
                continue
            pts.append(('sup%d' % k, G))
        for name, G in pts:
            if (key[0], key[1], name) in done:
                continue
            o = PointOracle(c, G) if name == 'lmin' else DistOracle(c, G, tol=1e-6)
            print('#', key, name, file=log, flush=True)
            res = column_generation(o, seconds=secs, price_seconds=secs, log=log)
            rec = {k: v for k, v in res.items() if not k.startswith('_')}
            ev = np.linalg.eigvalsh((G + G.conj().T) / 2).tolist()
            rec.update({'lib': d['lib'], 'idx': d['idx'], 'T': d['T'], 'point': name, 'eig': ev,
                        'track_robust': d['rob'], 'track_W': d['W']})
            # contradiction tests (only meaningful if converged)
            if rec.get('converged'):
                rec['below_track_robust'] = bool(d['rob'] is not None and rec['lp_upper'] < d['rob'] - 1e-6)
                rec['le_T'] = bool(rec['lp_upper'] <= d['T'] + 1e-9)
            with open(out, 'a') as f:
                f.write(json.dumps(rec, default=float) + '\n')
            print(key, name, rec.get('status'), rec.get('converged'), rec.get('lp_upper'), rec.get('best_lb'), 'rob', d['rob'], rec.get('time'), flush=True)

if __name__ == '__main__':
    main()
