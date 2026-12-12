#!/usr/bin/env python3
"""Fast valid lower bounds on the fractional POVM cover (G = I) for a list
of configurations: column generation restricted to random word subsets U
first (the fractional POVM cover of U is a lower bound for the full
instance; Farley bound at every iteration), stopping once LB > thr + 1e-6;
fall back to full column generation (early stop at thr) if needed.
Input JSON list of [lib, idx]; output JSONL (checkpointed)."""
import argparse
import json
import os
import random
import time
import warnings
from multiprocessing import Pool

warnings.filterwarnings('ignore')


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, usizes, thr, full_tl = arg
    from common import alice_from, Config, PC
    from hard_configs import sub_cg
    from cgx import column_generation_x
    t = time.time()
    rec = {'lib': lib, 'idx': list(idx), 'thr': thr}
    try:
        C = Config(alice_from(lib, idx))
        nb = len(C.words)
        cone = PC.Cone(C, None)
        if nb <= 243:
            # unexcludable words first (cheap for 243 words): a word whose own
            # eligible generators do not contain G = I in their cone cannot be
            # excluded by any Bob POVM -> no perfect game at G = I at all.
            elig = [0] * nb
            for g, m in enumerate(cone.masks):
                x = m
                while x:
                    low = x & -x
                    elig[low.bit_length() - 1] |= 1 << g
                    x ^= low
            bad = [w for w in range(nb) if elig[w] == 0 or not cone.feasible(elig[w])]
            rec['unexcludable_words'] = len(bad)
            if bad:
                rec['lb'] = 1e9
                rec['method'] = 'unexcludable-word'
                rec['err'] = None
                rec['time'] = time.time() - t
                return rec
        rng = random.Random(11)
        tries = []
        best = 0.0
        for us in usizes:
            us = min(us, nb)
            U = sorted(rng.sample(range(nb), us))
            lb, lp = sub_cg(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=180, stop_lb=thr)
            tries.append((us, round(lb, 4)))
            best = max(best, lb)
            if best > thr + 1e-6:
                break
        rec['subset_tries'] = tries
        rec['lb'] = best
        rec['method'] = 'subset'
        if best <= thr + 1e-6:
            res, cols, cone2, C2 = column_generation_x(alice_from(lib, idx), node_limit=300_000,
                                                      time_limit=full_tl, stop_lb=thr)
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
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--thr', type=float, required=True)
    ap.add_argument('--usizes', default='150,250,400')
    ap.add_argument('--full-tl', type=float, default=400)
    ap.add_argument('--procs', type=int, default=5)
    ap.add_argument('--skip', nargs='*', default=[], help='JSONL files whose configurations are already bounded above thr')
    args = ap.parse_args()
    usizes = tuple(int(x) for x in args.usizes.split(','))
    jobs = [(l, tuple(i)) for l, i in json.load(open(args.infile))]
    done = set()
    for fn in [args.out] + args.skip:
        if os.path.exists(fn):
            for line in open(fn):
                r = json.loads(line)
                if fn == args.out or (not r.get('err') and r.get('lb', 0) > args.thr + 1e-6):
                    done.add((r['lib'], tuple(r['idx'])))
    todo = [(l, i, usizes, args.thr, args.full_tl) for l, i in jobs if (l, i) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, maxtasksperchild=10) as P:
        for n, r in enumerate(P.imap_unordered(job, todo)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'], r.get('lb'), r.get('subset_tries'),
                  r.get('method'), (r.get('err') or '')[:200], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
