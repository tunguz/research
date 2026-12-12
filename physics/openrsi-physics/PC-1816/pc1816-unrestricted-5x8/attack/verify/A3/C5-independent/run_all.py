#!/usr/bin/env python3
"""Run the independent minimizer (mlm.py) on all numerical cores of a cegar5x8 state file,
plus a scaling test (vary m, i.e. the conditioning bound s3 >= 1/(2m)) on a few cores.

Usage: python -B run_all.py STATE.json OUT.jsonl [--procs 2]
Results are appended line by line (checkpointed).
"""
import argparse
import json
import math
import os
import time
from multiprocessing import get_context

from recount import compress


def job(args):
    from mlm import multistart
    tag, k, edges, P, seed, budget, max_starts, m = args
    t = time.time()
    r = multistart(edges, P, seed, budget_s=budget, max_starts=max_starts, polish_k=2, polish_iters=5000, m=m)
    r.pop('U')
    r['info'] = {kk: (float(v) if not isinstance(v, list) else v) for kk, v in r['info'].items()}
    return {'tag': tag, 'core': k, 'm': m, 'seed': seed, 'wall': time.time() - t, **r}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('out')
    ap.add_argument('--procs', type=int, default=2)
    a = ap.parse_args()
    st = json.load(open(a.state))
    nu = [(k, C, i) for k, (C, i) in enumerate(zip(st['cores'], st['core_info'])) if i['kind'] != 'exact']
    nu.sort(key=lambda t: t[2]['residual2'])
    done = set()
    if os.path.exists(a.out):
        for line in open(a.out):
            d = json.loads(line)
            done.add((d['tag'], d['core'], d['m']))
    jobs = []
    for rank, (k, C, info) in enumerate(nu):
        ce, P = compress(C)
        budget, ms = (20.0, 40) if rank < 16 else (8.0, 20)
        if ('main', k, 13) not in done:
            jobs.append(('main', k, ce, P, 900001 + 7919 * k, budget, ms, 13))
    # scaling test: lowest core, core closest to e=6, core closest to e=8, and core 12
    ex = {k: math.log(i['residual2'] / 2) / math.log(1 / 26) for k, C, i in nu}
    pick = [nu[0][0], min(ex, key=lambda k: abs(ex[k] - 6.0)), min(ex, key=lambda k: abs(ex[k] - 8.0)), 12]
    for k in dict.fromkeys(pick):
        ce, P = compress(st['cores'][k])
        for m in (20, 30):
            if ('scale', k, m) not in done:
                jobs.append(('scale', k, ce, P, 500003 + 31 * k + m, 10.0, 24, m))
    print(f'{len(jobs)} jobs; scaling cores {list(dict.fromkeys(pick))}', flush=True)
    ctx = get_context('spawn')
    t0 = time.time()
    with ctx.Pool(a.procs) as pool, open(a.out, 'a') as fo:
        for n, r in enumerate(pool.imap_unordered(job, jobs), 1):
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print(f'[{time.time()-t0:6.0f}s] {n}/{len(jobs)} {r["tag"]} core {r["core"]} m={r["m"]}: '
                  f'f={r["best_f"]:.3e} act={r["info"]["active"]} starts={r["n_starts"]} '
                  f'inside={r["realized_inside"]}', flush=True)


if __name__ == '__main__':
    main()
