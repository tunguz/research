#!/usr/bin/env python3
"""Second adversarial pass for the configurations with the tightest robust bounds:
extreme points of W in RANDOM directions (own W model) and midpoints of pairs of
extreme points; own column generation at each point.  NUMERICAL."""
import os, sys, json, time
import numpy as np
from mylib import Cfg, PointOracle, column_generation
from wmodel import WModel

HERE = os.path.dirname(os.path.abspath(__file__))

def rand_herm(rng):
    X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    H = X + X.conj().T
    H -= np.trace(H) / 3 * np.eye(3)
    return H / np.linalg.norm(H)

def main():
    secs = float(sys.argv[1]); ndir = int(sys.argv[2]); keys = json.loads(sys.argv[3])
    rob = {(d['lib'], tuple(d['idx'])): d for d in json.load(open(os.path.join(HERE, 'todo72.json')))}
    out = os.path.join(HERE, 'adv2_points.jsonl')
    log = open(os.path.join(HERE, 'adv2_detail.log'), 'a')
    for lib, idx in keys:
        d = rob[(lib, tuple(idx))]
        c = Cfg(lib, idx)
        wm = WModel(c)
        rng = np.random.default_rng(12345)
        ext = []
        for k in range(ndir):
            D = rand_herm(rng)
            s, v, G = wm.support(D)
            if G is None:
                continue
            ext.append(('rnd%d' % k, G))
        pts = list(ext)
        for k in range(0, len(ext) - 1, 2):
            pts.append(('mid%d' % k, (ext[k][1] + ext[k + 1][1]) / 2))
        for name, G in pts:
            o = PointOracle(c, G)
            print('#', lib, idx, name, file=log, flush=True)
            res = column_generation(o, seconds=secs, price_seconds=secs, log=log)
            rec = {k: v for k, v in res.items() if not k.startswith('_')}
            rec.update({'lib': lib, 'idx': idx, 'T': d['T'], 'point': name,
                        'eig': np.linalg.eigvalsh((G + G.conj().T) / 2).tolist(),
                        'G': [[[z.real, z.imag] for z in row] for row in G],
                        'track_robust': d['rob']})
            if rec.get('converged'):
                rec['below_track_robust'] = bool(d['rob'] is not None and rec['lp_upper'] < d['rob'] - 1e-6)
                rec['le_T'] = bool(rec['lp_upper'] <= d['T'] + 1e-9)
            with open(out, 'a') as f:
                f.write(json.dumps(rec, default=float) + '\n')
            print(lib, idx, name, rec.get('status'), rec.get('converged'), rec.get('lp_upper'), rec.get('best_lb'), 'rob', d['rob'], rec.get('time'), flush=True)

if __name__ == '__main__':
    main()
