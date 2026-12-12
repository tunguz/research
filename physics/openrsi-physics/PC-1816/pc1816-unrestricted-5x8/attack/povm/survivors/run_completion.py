#!/usr/bin/env python3
"""Steps 2(ii)-3 for a list of configurations: realizable projective masks,
exact minimum projective cover, several diverse k-element partial covers with
their survivor sets S, the single-POVM completion test for each S, the
largest single-POVM-excludable subset of S, and the exact CEGAR decision of
"k projective bases + 1 POVM".  Input JSON list of [lib, [idx...]].
Output JSONL (checkpointed)."""
import argparse
import json
import os
import time
import warnings
from multiprocessing import Pool

warnings.filterwarnings('ignore')


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, k, ncov, cegar_time = arg
    from common import alice_from, milp_min_cover, lp_cover_bound, popcount
    from completion import Completion
    t = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'k': k}
    try:
        Co = Completion(alice_from(lib, idx), realizable=True)
        rec['free'] = Co.free_stats
        rec['nmax_real'] = len(Co.masks)
        rec['lp_real'] = lp_cover_bound(Co.masks, Co.nb)
        kk, sol = milp_min_cover(Co.masks, Co.nb, time_limit=120)
        rec['min_real'] = kk
        pcs = Co.partial_covers(k, n=ncov)
        rows = []
        for cov, ch, S in pcs:
            ok = Co.completion_test(S)
            big, comp = Co.largest_excludable(S)
            rows.append({'covered': cov, 'survivors': len(S), 'S': S, 'povm_completes': bool(ok),
                         'largest_excludable': big, 'bb_complete': comp,
                         'chosen_kinds': [Co.ms[Co.masks[j]][0] for j in ch]})
        rec['partial'] = rows
        r = Co.cegar(k, time_limit=cegar_time)
        rec['cegar'] = {kk_: r[kk_] for kk_ in ('status', 'iters', 'ncores', 'core_sizes', 'single_bad', 'time')}
        if r['solution'] is not None:
            rec['cegar']['solution'] = {'survivors': r['solution']['survivors'],
                                        'chosen_masks': [hex(Co.masks[j]) for j in r['solution']['chosen']],
                                        'E': hex(r['solution']['E'])}
        rec['cores'] = r['cores'][:400]
        rec['err'] = None
    except Exception as e:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--k', type=int, required=True)
    ap.add_argument('--ncov', type=int, default=8)
    ap.add_argument('--cegar-time', type=float, default=900)
    ap.add_argument('--procs', type=int, default=8)
    args = ap.parse_args()
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.infile))]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, args.k, args.ncov, args.cegar_time) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=4) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            summ = None if r.get('err') else (r['min_real'], [(p['survivors'], p['povm_completes'], p['largest_excludable']) for p in r['partial']],
                                              r['cegar']['status'], r['cegar']['ncores'])
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], summ, r.get('err'), flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
