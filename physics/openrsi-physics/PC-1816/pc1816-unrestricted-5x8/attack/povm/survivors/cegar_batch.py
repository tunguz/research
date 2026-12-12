#!/usr/bin/env python3
"""Exact decision (modulo SDP numerics) of "k projective Bob bases + 1 Bob
POVM exclude every Alice word" with CONSERVATIVE projective masks (every free
triple counted as realizable: a superset of all projective bases, so an
'infeasible' answer does not depend on the numerical realizability check).
If a cover is found, the free masks it uses are checked for realizability.
Input JSON list of [lib, [idx...]]; output JSONL."""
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
    lib, idx, k, tl = arg
    from common import alice_from, popcount
    from completion import Completion
    t = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'k': k, 'masks': 'conservative'}
    try:
        Co = Completion(alice_from(lib, idx), realizable=False)
        rec['nmax'] = len(Co.masks)
        r = Co.cegar(k, time_limit=tl)
        rec.update({kk: r[kk] for kk in ('status', 'iters', 'ncores', 'core_sizes', 'single_bad')})
        rec['cegar_time'] = r['time']
        if r['solution'] is not None:
            ch = r['solution']['chosen']
            kinds = [Co.ms[Co.masks[j]] for j in ch]
            rec['solution'] = {'survivors': r['solution']['survivors'],
                               'kinds': [kv[0] for kv in kinds],
                               'chosen_masks': [hex(Co.masks[j]) for j in ch]}
            from evaluator import free_basis
            real = []
            for kv in kinds:
                if kv[0] == 'v':
                    real.append(free_basis(*kv[1]) is not None)
            rec['solution']['free_realizable'] = real
        rec['cores'] = r['cores'][:300]
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--k', type=int, required=True)
    ap.add_argument('--time-limit', type=float, default=900)
    ap.add_argument('--procs', type=int, default=4)
    args = ap.parse_args()
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.infile))]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, args.k, args.time_limit) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=4) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], r.get('status'), r.get('iters'),
                  r.get('ncores'), r.get('core_sizes'), r.get('err'), flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
