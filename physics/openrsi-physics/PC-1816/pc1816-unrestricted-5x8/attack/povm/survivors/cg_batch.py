#!/usr/bin/env python3
"""Fractional POVM cover (column generation over all Bob POVMs, G = I) for a
list of Alice configurations.  Input: JSON list of [lib, [basis indices]].
Output: JSONL (checkpointed; reruns skip finished configurations)."""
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
    lib, idx, node_limit, tlim, stop_lb, initc = arg
    from common import alice_from
    from cgx import column_generation_x
    t = time.time()
    try:
        res, cols, cone, C = column_generation_x(alice_from(lib, idx), node_limit=node_limit, time_limit=tlim, stop_lb=stop_lb, init_conservative=initc)
        res['init_conservative'] = initc
        res.update({'lib': lib, 'idx': list(idx), 'nwords': len(C.words), 'err': None,
                    'maxcol': max(bin(c).count('1') for c in cols)})
    except Exception as e:
        res = {'lib': lib, 'idx': list(idx), 'err': repr(e), 'time': time.time() - t}
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--node-limit', type=int, default=400_000)
    ap.add_argument('--time-limit', type=float, default=1200)
    ap.add_argument('--stop-lb', type=float, default=None)
    ap.add_argument('--init-conservative', action='store_true')
    args = ap.parse_args()
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.infile))]
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, args.node_limit, args.time_limit, args.stop_lb, args.init_conservative) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=20) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], r.get('lb'), r.get('lp_upper'),
                  r.get('status'), r.get('err'), flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
