#!/usr/bin/env python3
"""Verifier C4: robust re-check (all 2187 words, no pruning) of
  (a) my farthest converged point, (b) the track's reported witness point,
for every orbit of my run.  Distance to K_w = residual of an explicit PSD decomposition
(upper bound on the true distance); words above 1e-9 are re-solved with tighter Clarabel
settings (no equilibration) and the smaller of the two upper bounds is kept.  Numerical.
Usage: witness_recheck.py MYRUN.jsonl OUT.jsonl"""
import itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
import clarabel
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib
TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/wset7.jsonl'


def robust_maxdist(cfg, g, st2):
    cache = {}
    worst = (0.0, None)
    nre = 0
    for w in itertools.product(range(3), repeat=cfg.m):
        key = cfg.word_rays(w)
        if key not in cache:
            dv, st = cfg.dist(list(key), g)
            if dv > 1e-9:
                old = cfg.st; cfg.st = st2
                d2, _ = cfg.dist(list(key), g)
                cfg.st = old
                nre += 1
                dv = min(dv, d2)
            cache[key] = dv
        if cache[key] > worst[0]:
            worst = (cache[key], list(w))
    return worst, nre


def main():
    src, out = sys.argv[1], sys.argv[2]
    T = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(TR)}
    st2 = clarabel.DefaultSettings(); st2.verbose = False; st2.max_iter = 1000
    st2.tol_gap_abs = 1e-12; st2.tol_gap_rel = 1e-12; st2.tol_feas = 1e-12; st2.tol_ktratio = 1e-10
    st2.equilibrate_enable = False
    rays = wlib.e57_rays(); bases = wlib.e57_bases(rays)
    done = set()
    if os.path.exists(out):
        done = set(tuple(json.loads(l)['idx']) for l in open(out))
    with open(out, 'a') as f:
        for line in open(src):
            d = json.loads(line)
            idx = tuple(d['idx'])
            if idx in done:
                continue
            t0 = time.time()
            cfg = wlib.Config(list(idx), rays, bases)
            rec = {'idx': list(idx)}
            if 'my_witness' in d:
                k, s = d['my_witness']['k'], d['my_witness']['sign']
                g = np.array([r['g'] for r in d['directions'] if r['k'] == k and r['sign'] == s][0])
                (wd, ww), nre = robust_maxdist(cfg, g, st2)
                rec['my_witness'] = {'k': k, 'sign': s, 'robust_maxdist': wd, 'worst_word': ww, 'n_resolved': nre,
                                     'dist_from_I3': d['my_witness']['dist_from_I3']}
            tw = T[idx].get('witness')
            if tw is not None:
                Gt = np.array([[complex(a, b) for a, b in row] for row in tw['G']])
                g = wlib.h2x(Gt)
                (wd, ww), nre = robust_maxdist(cfg, g, st2)
                rec['track_witness'] = {'robust_maxdist': wd, 'worst_word': ww, 'n_resolved': nre,
                                        'dist_from_I3': float(np.linalg.norm(Gt - np.eye(3) / 3))}
            rec['time'] = time.time() - t0
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(rec, flush=True)


if __name__ == '__main__':
    main()
