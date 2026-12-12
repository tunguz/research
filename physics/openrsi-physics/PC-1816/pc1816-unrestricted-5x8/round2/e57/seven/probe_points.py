#!/usr/bin/env python3
"""Pointwise probe (extra, numerical): Farley lower bound on the fractional
POVM cover at the admissible state G* where the G = I clique stopped being
pairwise incompatible (clique_anystate.py 'compatible_points').  Same
subset column generation and best-first pricing as lb7.py, with the
FastCone oracle at G* (trace normalised to 3) and WITHOUT the G = I
projective masks (only singleton columns to start).  Stops once the bound
exceeds 6.  A bound > 6 at G* holds in a neighbourhood of G* (lower
semicontinuity) but says nothing about the rest of W.
Usage: probe_points.py OUT.jsonl [procs] [seconds]"""
import json
import os
import random
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors')


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    import numpy as np
    lib, idx, Gl, tl = arg
    import lb7
    from common import alice_from, Config, PC
    import fastcone as FCn
    t0 = time.time()
    rec = {'lib': lib, 'idx': list(idx)}
    try:
        G = np.array([[complex(a, b) for a, b in row] for row in Gl])
        G = 3 * G / np.real(np.trace(G))
        C = Config(alice_from(lib, idx))
        C.proj_masks = []
        nb = len(C.words)
        base = PC.Cone(C, G)
        cone = FCn.FastCone(base, G)
        elig = [0] * nb
        for g, m in enumerate(cone.masks):
            x = m
            while x:
                low = x & -x
                elig[low.bit_length() - 1] |= 1 << g
                x ^= low
        rng = random.Random(11)
        best = 0.0
        tries = []
        for us in (300, 700, 0):
            rem = tl - (time.time() - t0)
            if rem < 5:
                break
            U = list(range(nb)) if us == 0 else sorted(rng.sample(range(nb), us))
            lb, lp, status, hist, bmu = lb7.subset_cg(C, cone, elig, U, 6.0, rem, 4000)
            tries.append([len(U), lb, status, len(hist)])
            best = max(best, lb)
            if best > 6 + 1e-6:
                break
        ev = np.sort(np.linalg.eigvalsh(G / 3))[::-1]
        rec.update({'G_eig': ev.tolist(), 'lb': best, 'tries': tries, 'above6': best > 6 + 1e-6,
                    'oracle_odd': cone.odd, 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t0
    return rec


def main():
    out = sys.argv[1]
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    jobs = []
    for l in open(os.path.join(HERE, 'results', 'clique_anystate.jsonl')):
        r = json.loads(l)
        for cp in r.get('compatible_points', [])[:1]:
            jobs.append((r['lib'], tuple(r['idx']), cp['G'], tl))
    done = set()
    if os.path.exists(out):
        for line in open(out):
            r = json.loads(line)
            if not r.get('err'):
                done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if (j[0], j[1]) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, maxtasksperchild=10) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['idx'], 'lb %.4f' % r.get('lb', -1), 'eig', [round(x, 4) for x in r.get('G_eig', [])],
                  r.get('tries'), '%.0fs' % r['time'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
