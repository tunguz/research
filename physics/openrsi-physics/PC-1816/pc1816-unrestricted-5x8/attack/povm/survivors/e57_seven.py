#!/usr/bin/env python3
"""Complementary orientation of product 42 in the E57 library: Alice uses
SEVEN of the 22 E57 bases (2187 words) and Bob SIX arbitrary POVMs at the
maximally entangled state (by the party-swap symmetry of the maximally
entangled state this is the 6x7 game whose seven-setting party is confined
to the library).  For each orbit representative of 7-subsets (432-element
symmetry group):
  (1) column generation restricted to random word subsets U (the fractional
      POVM cover of U is a valid lower bound for the full instance); stop as
      soon as the Farley bound exceeds 6 (+1e-6);
  (2) if that fails, full column generation with early stop at 6.
Output JSONL (checkpointed)."""
import argparse
import itertools
import json
import os
import random
import time
import warnings
from multiprocessing import Pool

warnings.filterwarnings('ignore')
from common import *   # noqa


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    idx, usizes, thr = arg
    from hard_configs import sub_cg
    from cgx import column_generation_x
    t = time.time()
    rec = {'lib': 'e57', 'idx': list(idx)}
    try:
        C = Config(alice_from('e57', idx))
        nb = len(C.words)
        cone = PC.Cone(C, None)
        rng = random.Random(7)
        tries = []
        best = 0.0
        for us in usizes:
            U = sorted(rng.sample(range(nb), us))
            lb, lp = sub_cg(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=240, stop_lb=thr)
            tries.append((us, round(lb, 4)))
            best = max(best, lb)
            if best > thr + 1e-6:
                break
        rec['subset_tries'] = tries
        rec['lb'] = best
        rec['method'] = 'subset'
        if best <= thr + 1e-6:
            res, cols, cone2, C2 = column_generation_x(alice_from('e57', idx), node_limit=300_000,
                                                      time_limit=600, stop_lb=thr)
            rec['full'] = {k: res[k] for k in ('lb', 'lp_upper', 'status', 'iters', 'time')}
            if res['lb'] > best:
                rec['lb'] = res['lb']
                rec['method'] = 'full'
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-600:]
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=6)
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'e57_seven.jsonl'))
    ap.add_argument('--thr', type=float, default=6.0)
    args = ap.parse_args()
    LS.init('e57')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 6)
    t = time.time()
    reps = OS.representatives_fast(len(LS.BASES), perms, k=7)
    print('7-subsets', sum(1 for _ in itertools.combinations(range(22), 7)), 'orbit reps', len(reps),
          '%.0fs' % (time.time() - t), flush=True)
    json.dump({'group': len(perms), 'k': 7, 'reps': [list(r) for r in reps]},
              open(args.out.replace('.jsonl', '_reps.json'), 'w'))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [(r, (250, 400, 700), args.thr) for r in reps if tuple(r) not in done]
    print('todo', len(todo), flush=True)
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=10) as P:
        for n, rec in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), rec['idx'], rec.get('lb'), rec.get('subset_tries'),
                  rec.get('method'), (rec.get('err') or '')[:200], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
