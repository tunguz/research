#!/usr/bin/env python3
"""Consistency check (numerical): every CERTIFIED edge set should defeat the numerical realizer
nonmax/real3.py (same model as the checker, restricted to diagonal G with |log g| <= 5).
A certified edge set that the realizer solves to residual^2 < 1e-20 with pairwise distinct rays
would expose a checker or engine bug.  Results are appended to certified_vs_realizer.jsonl.

usage: certified_vs_realizer.py [--workers 2] [--starts 8] [--deadline-min 15]
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
CERTIFY = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'certify'))
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'nonmax'))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], len(parts)


def work(args):
    fn, edges, starts = args
    sys.path.insert(0, NONMAX)
    import numpy as np
    import real3 as R3
    ce, Pc = compress(edges)
    best, bz = float('inf'), None
    t0 = time.time()
    for s in range(starts):
        try:
            c, z = R3.Problem(Pc, ce).solve(s, max_nfev=3000)
        except Exception:
            c, z = float('inf'), None
        if c < best:
            best, bz = c, z
        if best < 1e-20:
            break
    overlap = None
    if bz is not None and best < 1e-20:
        U, g, _ = R3.unpack(bz, Pc)
        vecs = [U[x][:, i] for x in range(Pc) for i in range(3)]
        overlap = max(abs(np.vdot(a, b)) / (np.linalg.norm(a) * np.linalg.norm(b))
                      for k, a in enumerate(vecs) for b in vecs[k + 1:])
    return {'file': fn, 'edges': len(edges), 'settings': Pc, 'best_residual2': best,
            'realizable': bool(best < 1e-20), 'max_ray_overlap_if_realized': overlap,
            'seconds': round(time.time() - t0, 1)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--starts', type=int, default=8)
    ap.add_argument('--deadline-min', type=float, default=15.0)
    a = ap.parse_args()
    d = os.path.join(CERTIFY, 'certificates')
    out = os.path.join(HERE, 'certified_vs_realizer.jsonl')
    done = set()
    if os.path.exists(out):
        done = {json.loads(l)['file'] for l in open(out) if l.strip()}
    jobs = []
    for fn in sorted(f for f in os.listdir(d) if f.endswith('.json')):
        if fn in done:
            continue
        cert = json.load(open(os.path.join(d, fn)))
        jobs.append((fn, [tuple(map(tuple, e)) for e in cert['edges']], a.starts))
    t_end = time.time() + 60 * a.deadline_min
    ctx = get_context('spawn')
    with ctx.Pool(a.workers) as pool, open(out, 'a') as fh:
        for rec in pool.imap_unordered(work, jobs):
            fh.write(json.dumps(rec) + '\n')
            fh.flush()
            if time.time() > t_end:
                print('deadline reached; stopping', flush=True)
                pool.terminate()
                break
    recs = [json.loads(l) for l in open(out) if l.strip()]
    print(json.dumps({'checked': len(recs), 'realizable': [r for r in recs if r['realizable']],
                      'min_residual2': min(r['best_residual2'] for r in recs)}, indent=1))


if __name__ == '__main__':
    main()
