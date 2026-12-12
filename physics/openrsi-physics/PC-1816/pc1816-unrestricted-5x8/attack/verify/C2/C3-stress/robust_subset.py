#!/usr/bin/env python3
"""C3-stress: replicate the track's fast_lb subset-first bound EXACTLY
(same random word subsets: random.Random(11), sizes 150 then 243; same
hard_configs.sub_cg; node_limit 200000, max_iter 150, tl 180) but with the
conservative RobustCone oracle of robust_cg.py, and without early stopping
at thr (stop_lb=None) unless --stop is given.  Also records the strict-oracle
(track) value for comparison when --strict is given.
Usage: robust_subset.py LIB I,J,K,L,M [--tol 1e-4] [--strict] [--maxit 150]"""
import argparse
import json
import os
import random
import sys
import time
import warnings

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from robust_cg import RobustCone, alice_from, Config, PC      # noqa: E402
from hard_configs import sub_cg                                # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib'); ap.add_argument('idx')
    ap.add_argument('--tol', type=float, default=1e-4)
    ap.add_argument('--strict', action='store_true')
    ap.add_argument('--maxit', type=int, default=150)
    ap.add_argument('--tl', type=float, default=180)
    ap.add_argument('--stop', type=float, default=None)
    a = ap.parse_args()
    idx = tuple(int(t) for t in a.idx.split(','))
    C = Config(alice_from(a.lib, idx))
    nb = len(C.words)
    if a.strict:
        cone = PC.Cone(C, None)
    else:
        cone = RobustCone(C, None)
        cone.tol = a.tol
    rng = random.Random(11)
    out = {'lib': a.lib, 'idx': list(idx), 'oracle': 'strict' if a.strict else 'robust tol %g' % a.tol, 'tries': []}
    for us in (150, 243):
        U = sorted(rng.sample(range(nb), min(us, nb)))
        t = time.time()
        lb, lp = sub_cg(C, cone, U, nb, node_limit=200_000, max_iter=a.maxit, tl=a.tl, stop_lb=a.stop)
        out['tries'].append([us, lb, lp, round(time.time() - t, 1)])
        print(a.lib, idx, out['oracle'], 'U', us, 'LB', lb, 'final LP', lp, '%.0fs' % (time.time() - t), flush=True)
    with open(os.path.join(HERE, 'robust_subset.jsonl'), 'a') as f:
        f.write(json.dumps(out) + '\n')


if __name__ == '__main__':
    main()
