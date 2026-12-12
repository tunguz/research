#!/usr/bin/env python3
"""C6 coverage check 4: at EVERY tested point with t > 0 (233 main + 96 near-I),
certify T(m)+1 words of the track's pairwise-incompatible set S with this
folder's independent distance certificates (pair_recheck.dual_distance).
Greedy over S in stored order: a word is added if every pair with the words
already chosen has a certified positive distance.  Success at a point means
'at least T(m)+1 Bob settings at that G' independently of the track's Cone
code.  For the flagged point (stored |S| = 6 = T(7)) the 9-word set of
flag_indep_..._s7.json is used instead (fully re-checked in pair_recheck.json).
Label: numerical with explicit margins.
"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pair_recheck as PR  # noqa: E402


def job(args):
    os.environ['OMP_NUM_THREADS'] = '1'
    name, point, G, S, target, src = args
    specs = PR.load_specs()
    bases = PR.bases_of(specs[name])
    words = list(itertools.product(*[range(3) for _ in bases]))
    G = np.asarray(G)
    G = (G + G.conj().T) / 2
    G = G / np.trace(G).real
    cache = {}

    def cert(i, j):
        key = (min(i, j), max(i, j))
        if key in cache:
            return cache[key]
        rw = [bases[x][o] for x, o in enumerate(words[i])]
        rs = [bases[x][o] for x, o in enumerate(words[j])]
        lines, planes = PR.pair_generators(rw, rs)
        span = [*lines] + [v for U in planes for v in U.T]
        rank = np.linalg.matrix_rank(np.array(span), tol=1e-9) if span else 0
        if rank < 3:
            cache[key] = (True, float('inf'))
            return cache[key]
        info, st = PR.dual_distance(G, lines, planes)
        ok = bool(info and info['d_cert'] > 1e-7 and info['ok_lines'] and info['ok_planes'])
        cache[key] = (ok, info['d_cert'] if info else None)
        return cache[key]
    t0 = time.time()
    chosen = []
    dmin = float('inf')
    nfail = 0
    for w in S:
        good = True
        ds = []
        for c in chosen:
            ok, d = cert(w, c)
            if not ok:
                good = False
                nfail += 1
                break
            ds.append(d)
        if good:
            chosen.append(w)
            if ds:
                dmin = min(dmin, min(ds))
        if len(chosen) >= target + 1:
            break
    return {'name': name, 'point': point, 'src': src, 'target': target, 'stored_size': len(S),
            'certified_size': len(chosen), 'need': target + 1, 'ok': len(chosen) >= target + 1,
            'min_d_cert': dmin if dmin < float('inf') else None, 'failed_pairs_seen': nfail,
            'pairs_tested': len(cache), 'time': round(time.time() - t0, 1)}


def main():
    procs = int(sys.argv[sys.argv.index('--procs') + 1]) if '--procs' in sys.argv else 1
    recs = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for line in open(os.path.join(PR.FAM, 'data', fn)):
            r = json.loads(line)
            r['src'] = fn
            recs.append(r)
    best = {}
    for r in recs:
        k = (r['name'], r['point'])
        if k not in best or r['indep_lb'] > best[k]['indep_lb']:
            best[k] = r
    fl = json.load(open(os.path.join(PR.FAM, 'data', 'flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json')))
    jobs = []
    for (nm, pt), r in sorted(best.items()):
        if r['t'] <= 0:
            continue
        S = r['indep_set']
        src = r['src']
        if (nm, pt) == (fl['name'], fl['point']):
            S = fl['indep_set']
            src = 'flag_indep_s7'
        G = np.array([[complex(*z) for z in row] for row in r['G']])
        jobs.append((nm, pt, G, S, r['target'], src))
    print('points', len(jobs), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    out = []
    t0 = time.time()
    outp = os.path.join(HERE, 'subset_all.json')
    with ctx.Pool(procs) as P:
        for res in P.imap_unordered(job, jobs):
            out.append(res)
            if len(out) % 10 == 0 or not res['ok']:
                print('%.0fs done %d/%d last %s %s ok=%s cert=%d/%d min_d=%s fails=%d' % (
                    time.time() - t0, len(out), len(jobs), res['name'], res['point'], res['ok'],
                    res['certified_size'], res['need'], res['min_d_cert'], res['failed_pairs_seen']), flush=True)
                json.dump(out, open(outp, 'w'), indent=1)
    json.dump(out, open(outp, 'w'), indent=1)
    bad = [r for r in out if not r['ok']]
    print('finished %.0fs points=%d ok=%d not_ok=%d min_d=%s' % (
        time.time() - t0, len(out), len(out) - len(bad), len(bad),
        min(r['min_d_cert'] for r in out if r['min_d_cert'] is not None)), flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
