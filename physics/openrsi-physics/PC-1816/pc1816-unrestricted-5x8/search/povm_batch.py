#!/usr/bin/env python3
"""Run the general-POVM weighted-counting test (povm_check.check) on the
near-miss Alice configurations saved by orbit_sweep.py (fractional projective
cover <= 12.5).  Maximally entangled state unless --anyG."""
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import library_sweep as LS
import povm_check as PC


def job(arg):
    lib, idx, anyG = arg
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    t = time.time()
    import warnings
    warnings.filterwarnings('ignore')
    try:
        tpovm, done = PC.column_generation(alice, verbose=False, node_limit=150_000)
        # heavy=True means "8 POVM settings not excluded by the fractional bound"
        return lib, idx, tpovm, (not done) or tpovm <= 8 + 1e-6, time.time() - t, None
    except Exception as e:
        return lib, idx, None, None, time.time() - t, repr(e)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('libs', nargs='+')
    ap.add_argument('--anyG', action='store_true')
    ap.add_argument('--maxlp', type=float, default=12.5)
    ap.add_argument('--procs', type=int, default=34)
    ap.add_argument('--out', required=True)
    ap.add_argument('--skip', default=None, help='jsonl of configurations already done')
    ap.add_argument('--maxlp-lib', nargs='*', default=[], help='per-library caps, e.g. gauss2=11.5')
    args = ap.parse_args()
    caps = {kv.split('=')[0]: float(kv.split('=')[1]) for kv in args.maxlp_lib}
    done = set()
    if args.skip:
        for l in open(args.skip):
            r = json.loads(l); done.add((r[0], tuple(r[1])))
    jobs = []
    here = os.path.dirname(os.path.abspath(__file__))
    for lib in args.libs:
        d = json.load(open(os.path.join(here, 'results', 'orbits_%s.json' % lib)))
        for idx, lp, k in d['near']:
            if lp <= min(args.maxlp, caps.get(lib, 99)) and (lib, tuple(idx)) not in done:
                jobs.append((lib, tuple(idx), args.anyG))
    print('configurations', len(jobs), flush=True)
    out = []
    log = open(args.out + 'l', 'w')
    with Pool(args.procs) as P:
        for r in P.imap_unordered(job, jobs):
            out.append(r)
            log.write(json.dumps(list(r)) + '\n'); log.flush()
            lib, idx, tstar, heavy, dt, err = r
            if heavy or err:
                print('ATTENTION', r, flush=True)
    n_ok = sum(1 for r in out if r[3] is False)
    print('done: %d configurations, %d with fractional POVM cover > 8, %d flagged, %d errors'
          % (len(out), n_ok, sum(1 for r in out if r[3]), sum(1 for r in out if r[5])))
    json.dump([list(r) for r in out], open(args.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
