#!/usr/bin/env python3
"""Any-shared-state test (povm_check.any_state_check) on the near-miss Alice
configurations with the smallest fractional POVM cover numbers."""
import argparse
import json
import os
import sys
import time
import warnings
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def job(arg):
    warnings.filterwarnings('ignore')
    import library_sweep as LS
    import povm_check as PC
    lib, idx = arg
    LS.init(lib)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    t = time.time()
    try:
        r = PC.any_state_check(alice, verbose=False)
        return lib, idx, r, time.time() - t, None
    except Exception as e:
        return lib, idx, None, time.time() - t, repr(e)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--povm', default="results/povm_cg_part1.json")
    ap.add_argument('--top', type=int, default=66)
    ap.add_argument('--procs', type=int, default=33)
    ap.add_argument('--out', required=True)
    args = ap.parse_args()
    here = os.path.dirname(os.path.abspath(__file__))
    rows = []
    for f in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        p = os.path.join(here, 'results', f)
        if os.path.exists(p):
            rows += [json.loads(l) for l in open(p)]
    # Cabello's configuration (fractional cover exactly 9) is covered by the
    # variable-state kit; skip it here.
    rows = [r for r in rows if r[2] is not None and r[2] > 9.5]
    rows.sort(key=lambda r: r[2])
    jobs = [(r[0], tuple(r[1])) for r in rows[:args.top]]
    print('configurations', len(jobs), 'POVM fractional covers', rows[0][2], '...', rows[min(len(rows), args.top) - 1][2], flush=True)
    out = []
    log = open(os.path.join(here, args.out) + 'l', 'w')
    with Pool(args.procs) as P:
        for r in P.imap_unordered(job, jobs):
            out.append(r)
            log.write(json.dumps(list(r)) + '\n'); log.flush()
            print(r, flush=True)
    from collections import Counter
    print('done', dict(Counter(str(r[2]) for r in out)))
    json.dump([list(r) for r in out], open(os.path.join(here, args.out), 'w'), indent=1)


if __name__ == '__main__':
    main()
