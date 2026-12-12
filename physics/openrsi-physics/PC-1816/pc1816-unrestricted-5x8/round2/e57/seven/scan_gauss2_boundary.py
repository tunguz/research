#!/usr/bin/env python3
"""Locate the gauss2 five-basis orbits whose conservative projective LP is
12.5 up to float rounding but which the archived near-miss list (strict test
lp <= 12.5) left out.  Same computation as search/library_sweep.evaluate:
conservative candidate masks (all free triples), prefilter 8*big < #words,
HiGHS LP.  Orbits already scanned by the C2 coverage skeptic
(attack/verify/C2/C3-coverage/scan_gauss2.jsonl, read only) are not
recomputed; their LP values are merged.  Numerical (HiGHS).  Output JSONL in
this folder (checkpointed), then a summary JSON."""
import json
import os
import sys
import time
from multiprocessing import Pool

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(ROOT, 'search'))


def init(lib):
    import warnings
    warnings.filterwarnings('ignore')
    for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        os.environ[v] = '1'
    import library_sweep as LS
    LS.init(lib)


def job(idx):
    import library_sweep as LS
    from evaluator import Config
    from cover import popcount, lp_cover_bound
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    nw = len(C.words)
    pre = 8 * big < nw
    return {'idx': list(idx), 'big': big, 'prefiltered': pre, 'lp': None if pre else lp_cover_bound(list(ms), nw)}


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    lib = 'gauss2'
    reps = [tuple(r) for r in json.load(open(os.path.join(ROOT, 'search/results/reps_%s.json' % lib)))]
    sk = os.path.join(ROOT, 'attack/verify/C2/C3-coverage/scan_gauss2.jsonl')
    known = {}
    for l in open(sk):
        r = json.loads(l)
        known[tuple(r['idx'])] = r
    out = os.path.join(HERE, 'results', 'gauss2_scan.jsonl')
    done = {}
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            done[tuple(r['idx'])] = r
    todo = [r for r in reps if r not in known and r not in done]
    print('reps', len(reps), 'skeptic-scanned', len(known), 'done', len(done), 'todo', len(todo), flush=True)
    t = time.time()
    with open(out, 'a') as f, Pool(procs, initializer=init, initargs=(lib,)) as P:
        for n, r in enumerate(P.imap_unordered(job, todo, chunksize=16)):
            f.write(json.dumps(r) + '\n')
            if n % 5000 == 0:
                f.flush()
                print(n, '%.0fs' % (time.time() - t), flush=True)
    # summary
    allr = dict(known)
    for l in open(out):
        r = json.loads(l)
        allr[tuple(r['idx'])] = r
    near = json.load(open(os.path.join(ROOT, 'search/results/orbits_gauss2.json')))['near']
    near_set = {tuple(x[0]) for x in near}
    boundary = sorted([(list(k), r['lp']) for k, r in allr.items()
                       if r['lp'] is not None and abs(r['lp'] - 12.5) < 5e-4 and k not in near_set])
    r125 = sum(1 for r in allr.values() if r['lp'] is not None and round(r['lp'], 3) == 12.5)
    lp_le = sum(1 for r in allr.values() if r['lp'] is not None and r['lp'] <= 12.5)
    summ = {'reps': len(reps), 'covered': len(allr), 'missing': len(set(reps) - set(allr)),
            'round3_eq_12.5': r125, 'lp_le_12.5': lp_le, 'near_list': len(near_set),
            'near_list_lp_le_12.5_found': sum(1 for k in near_set if k in allr and allr[k]['lp'] is not None and allr[k]['lp'] <= 12.5 + 5e-4),
            'boundary_not_in_near_list': [[k, repr(v)] for k, v in boundary], 'time': time.time() - t}
    json.dump(summ, open(os.path.join(HERE, 'results', 'gauss2_scan_summary.json'), 'w'), indent=1)
    print(json.dumps(summ), flush=True)


if __name__ == '__main__':
    main()
