#!/usr/bin/env python3
"""Parallel driver for the EXACT dead-word certificates (exact_dead_words.py
for e57 over Q(w); exact_dead_words_qi.py for gauss2/real2 over Q(i)).
Input: JSON list of [lib, idx]; output JSONL with one record per
configuration (certified word and the rational dual matrix H)."""
import argparse
import itertools
import json
import os
import time
import warnings
from multiprocessing import Pool

warnings.filterwarnings('ignore')
_STATE = {}


def init():
    import warnings
    warnings.filterwarnings('ignore')


def job(arg):
    lib, idx = arg
    import numpy as np
    import cvxpy as cp
    if lib == 'e57':
        import exact_dead_words as M
    else:
        import exact_dead_words_qi as M
    import library_sweep as LS          # search/ is on sys.path after importing M
    if _STATE.get('lib') != lib:
        LS.init(lib)
        _STATE['lib'] = lib
        _STATE['ER'] = [M.exact_ray(v) for v in LS.RAYS]
    ER = _STATE['ER']
    t = time.time()
    bases = [LS.BASES[b] for b in idx]
    found, tried = None, 0
    for word in itertools.product(range(3), repeat=len(idx)):
        rays_c = [LS.RAYS[bases[x][word[x]]] for x in range(len(idx))]
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in rays_c]
        expr = 0
        for X, a in zip(Xs, rays_c):
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            expr = expr + U @ X @ U.conj().T
        pr = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + [X >> 0 for X in Xs])
        pr.solve(solver=cp.CLARABEL)
        if pr.status in ('optimal', 'optimal_inaccurate'):
            continue
        tried += 1
        rays_e = [ER[bases[x][word[x]]] for x in range(len(idx))]
        cert = M.certify(rays_e, rays_c)
        if cert is not None:
            found = {'word': list(word), 'certificate': cert}
            break
        if tried >= 10:
            break
    return {'lib': lib, 'idx': list(idx), 'certified_word': found, 'tried': tried, 'time': time.time() - t}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=4)
    args = ap.parse_args()
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.infile))]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if j not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, initializer=init) as P:
        for n, r in enumerate(P.imap_unordered(job, todo, chunksize=4)):
            f.write(json.dumps(r) + '\n'); f.flush()
            if n % 50 == 0 or r['certified_word'] is None:
                print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'],
                      'certified' if r['certified_word'] else 'NOT certified (tried %d)' % r['tried'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
