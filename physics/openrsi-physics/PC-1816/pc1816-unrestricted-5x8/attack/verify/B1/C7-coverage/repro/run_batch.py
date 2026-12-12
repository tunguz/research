#!/usr/bin/env python3
"""Certify a list of saved cores in parallel; write one JSON certificate per certified core.

usage: run_batch.py STATE_JSON P TAG [--workers 4] [--max-D 7] [--allow-distinct] [--only i,j,...]
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def work(args):
    k, P, core, max_D, allow_distinct, outdir, tag, tl, budget, pfD = args
    import exact_engine as E
    t0 = time.time()
    try:
        cert = E.certify(P, core, allow_distinct=allow_distinct, max_D=max_D, time_limit=tl, budget=budget,
                         pf_max_D=pfD)
    except Exception as ex:  # keep the batch alive, but report
        return k, None, f'error {type(ex).__name__}: {ex}', time.time() - t0
    if cert is None:
        return k, None, 'none', time.time() - t0
    cert['source'] = {'tag': tag, 'core_index': k}
    path = os.path.join(outdir, f'{tag}_core{k:03d}.json')
    with open(path, 'w') as f:
        json.dump(cert, f)
    desc = cert['method']
    if cert['method'] == 'algebraic':
        desc += f" mode={cert.get('mode')} ref={cert['reference']} D={cert['positivstellensatz']['degree']}"
        desc += ' phase-fixed' if cert.get('phase_fix') else ''
    desc += ' distinct' if cert['assumptions']['distinct_rays'] else ''
    return k, path, desc, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('P', type=int)
    ap.add_argument('tag')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--max-D', type=int, default=7)
    ap.add_argument('--allow-distinct', action='store_true')
    ap.add_argument('--only', default='')
    ap.add_argument('--skip-done', action='store_true')
    ap.add_argument('--lp-time', type=float, default=60.0)
    ap.add_argument('--budget', type=float, default=600.0)
    ap.add_argument('--pf-max-D', type=int, default=0)
    a = ap.parse_args()
    cores = json.load(open(a.state))['cores']
    outdir = os.path.join(HERE, 'certificates')
    os.makedirs(outdir, exist_ok=True)
    idx = [int(x) for x in a.only.split(',') if x] or list(range(len(cores)))
    if a.skip_done:
        idx = [k for k in idx if not os.path.exists(os.path.join(outdir, f'{a.tag}_core{k:03d}.json'))]
    jobs = [(k, a.P, cores[k], a.max_D, a.allow_distinct, outdir, a.tag, a.lp_time, a.budget, a.pf_max_D)
            for k in idx]
    ctx = get_context('spawn')
    t0 = time.time()
    with ctx.Pool(a.workers) as pool:
        for k, path, desc, dt in pool.imap_unordered(work, jobs):
            print(f'[{time.time()-t0:7.1f}s] {a.tag} core {k:3d} ({len(cores[k])} edges): {desc}  ({dt:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
