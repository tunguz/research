#!/usr/bin/env python3
"""Numerical re-checks of the gauss2 rescan behind claim C3 (track E2),
using the archived pipeline (search/library_sweep, evaluator, cover; read-only
imports, run with python -B).  2 worker processes.
  A. the six claimed orbits: fresh conservative projective LP;
  B. a reproducibility sample: 600 random rows of E2's own scan file
     (seed 20261207), LP recomputed and compared with the stored value;
  C. every prefiltered orbit whose LP the merged rescan never computed
     (lp None, 2,487 orbits): LP computed WITHOUT the prefilter, to see whether
     any orbit outside the near list (prefiltered by the archive) has LP <= 12.5.
Numerical (HiGHS).  Checkpointed JSONL: rescan_checks.jsonl; summary
rescan_checks_summary.json."""
import json
import os
import random
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
SIX = [(1, 9, 23, 37, 39), (1, 39, 45, 63, 68), (3, 9, 17, 19, 23), (3, 9, 17, 19, 24),
       (3, 15, 35, 38, 62), (3, 15, 36, 37, 62)]


def init():
    import warnings
    warnings.filterwarnings('ignore')
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        os.environ[v] = '1'
    import library_sweep as LS
    LS.init('gauss2')


def job(task):
    tag, idx = task
    import library_sweep as LS
    from evaluator import Config
    from cover import popcount, lp_cover_bound
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    bigall = max((popcount(m) for m in ms), default=0)
    nw = len(C.words)
    lp = lp_cover_bound(list(ms), nw)
    return {'tag': tag, 'idx': list(idx), 'big': big, 'big_all_kinds': bigall, 'nw': nw,
            'prefiltered': 8 * big < nw, 'lp': lp}


def main():
    sk = [json.loads(l) for l in open(os.path.join(ROOT, 'attack/verify/C2/C3-coverage/scan_gauss2.jsonl'))]
    e2 = [json.loads(l) for l in open(os.path.join(ROOT, 'round2/e57/seven/results/gauss2_scan.jsonl'))]
    allr = {}
    for r in sk + e2:
        allr.setdefault(tuple(r['idx']), r)
    rng = random.Random(20261207)
    sample = rng.sample([tuple(r['idx']) for r in e2 if r['lp'] is not None], 600)
    none = sorted(k for k, r in allr.items() if r['lp'] is None)
    tasks = [('six', s) for s in SIX] + [('sample', s) for s in sample] + [('none', s) for s in none]
    out = os.path.join(HERE, 'rescan_checks.jsonl')
    done = set()
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            done.add((r['tag'], tuple(r['idx'])))
    todo = [t for t in tasks if (t[0], tuple(t[1])) not in done]
    print('tasks', len(tasks), 'done', len(done), 'todo', len(todo), flush=True)
    t0 = time.time()
    with open(out, 'a') as f, Pool(2, initializer=init) as P:
        for n, r in enumerate(P.imap_unordered(job, todo, chunksize=4)):
            f.write(json.dumps(r) + '\n')
            if n % 100 == 0:
                f.flush()
                print(n, '%.0fs' % (time.time() - t0), flush=True)
    rows = [json.loads(l) for l in open(out)]
    summ = {'tasks': len(tasks), 'rows': len(rows)}
    six = [r for r in rows if r['tag'] == 'six']
    summ['six'] = [[r['idx'], repr(r['lp']), r['prefiltered'], 12.5 < r['lp'] < 12.5005] for r in six]
    smp = [r for r in rows if r['tag'] == 'sample']
    diffs = [abs(r['lp'] - allr[tuple(r['idx'])]['lp']) for r in smp]
    summ['sample_n'] = len(smp)
    summ['sample_max_absdiff_vs_stored'] = max(diffs) if diffs else None
    summ['sample_mismatch_gt_1e-9'] = sum(1 for d in diffs if d > 1e-9)
    nn = [r for r in rows if r['tag'] == 'none']
    summ['none_n'] = len(nn)
    summ['none_all_prefiltered'] = all(r['prefiltered'] for r in nn)
    summ['none_min_lp'] = min((r['lp'] for r in nn), default=None)
    summ['none_lp_le_12.5005'] = [[r['idx'], r['lp']] for r in nn if r['lp'] <= 12.5005]
    summ['none_min_big_all_kinds'] = min((r['big_all_kinds'] for r in nn), default=None)
    summ['time'] = time.time() - t0
    json.dump(summ, open(os.path.join(HERE, 'rescan_checks_summary.json'), 'w'), indent=1)
    print(json.dumps(summ), flush=True)


if __name__ == '__main__':
    main()
