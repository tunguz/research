#!/usr/bin/env python3
"""Verifier C3-logic: is the greedy non-coincidence set of a library certificate of minimum size?
For a deterministic sample of certificates with |N| >= 2, try every single cross pair n of the five
settings that is not an edge of the archived core: closure (power limit 4) with ALL archived edges
and N = {n}.  If some singleton closes, the certificate's |N| is not the minimum the closure allows.
usage: singleton_probe.py OUT.jsonl SAMPLE_SIZE
"""
import itertools
import json
import os
import random
import sys
import time

sys.dont_write_bytecode = True
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2/steered/coincident')


def vk(p):
    a, b = tuple(p[0]), tuple(p[1])
    return (a, b) if a < b else (b, a)


def worker(task):
    sys.dont_write_bytecode = True
    if TRACK not in sys.path:
        sys.path.insert(0, TRACK)
    import cclosure as CC
    t0 = time.time()
    E_all = task['E_all']
    Es = set(E_all)
    V = [(x, i) for x in range(5) for i in range(3)]
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0] and (u, v) not in Es]
    hits = []
    for n in cross:
        c, u = CC.certify_comb(5, E_all, [], [n], 4)
        if c is not None:
            hits.append([list(n[0]), list(n[1])])
    return {'file': task['file'], 'nN': task['nN'], 'singletons_tried': len(cross), 'closing_singletons': hits,
            'sec': round(time.time() - t0, 1)}


def main():
    outp, k = sys.argv[1], int(sys.argv[2])
    lib = json.load(open(os.path.join(TRACK, 'lib/P5.json')))
    arch = {}
    for src in lib['sources']:
        tag, path = src.split('=', 1)
        arch[tag] = json.load(open(os.path.join(TRACK, path)))['cores']
    cdir = os.path.join(TRACK, 'lib/P5_certs_v2')
    tasks = []
    for fn in sorted(os.listdir(cdir)):
        c = json.load(open(os.path.join(cdir, fn)))
        nN = len(c.get('noncoincidences', []))
        if nN >= 2:
            s = c['source']
            tasks.append({'file': fn, 'nN': nN, 'E_all': sorted({vk(p) for p in arch[s['archive']][s['archive_index']]})})
    random.Random(20261207).shuffle(tasks)
    tasks = tasks[:k]
    print(f'{len(tasks)} tasks', flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    with ctx.Pool(2) as pool, open(outp, 'a') as fh:
        for j, r in enumerate(pool.imap_unordered(worker, tasks)):
            fh.write(json.dumps(r) + '\n')
            fh.flush()
            print(f'[{time.time()-t0:7.1f}s] {j+1}/{len(tasks)} {r["file"]} nN={r["nN"]} hits={len(r["closing_singletons"])}', flush=True)
    print('done', flush=True)


if __name__ == '__main__':
    main()
