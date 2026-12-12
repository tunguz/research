#!/usr/bin/env python3
"""Driver: independent Riemannian-LM re-test (rlm.py) of the track's numerically blocked cores.
Usage: python -B run_rlm.py --which new_numerical|pre_numerical --starts 150 --minutes 12 --out FILE"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import rlm  # noqa: E402

ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')
PRE = os.path.join(ROOT, 'attack/state/cegar5x8/preload_cores.json')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--which', default='new_numerical')
    ap.add_argument('--starts', type=int, default=150)
    ap.add_argument('--iters', type=int, default=800)
    ap.add_argument('--minutes', type=float, default=12)
    ap.add_argument('--seed', type=int, default=777)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(STATE))
    pre = json.load(open(PRE))['cores']
    items = []
    if a.which == 'new_numerical':
        for i, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
            if inf['kind'] != 'exact':
                items.append((i, C, inf.get('residual2'), inf.get('confirm_stage', 2), inf.get('active')))
        items.sort(key=lambda t: (t[3], t[2]))      # stage-1-only confirmations first, lowest residual first
    elif a.which == 'pre_numerical':
        for i, c in enumerate(pre):
            if not c['exact']:
                items.append((i, c['edges'], c.get('A2_min_residual2'), 0, c.get('A2_active')))
        items.sort(key=lambda t: (t[2] if t[2] is not None else 1.0))
    elif a.which == 'all_exact':
        # every exact core (new + preloaded): a realization with DISTINCT rays strictly inside would refute it
        for i, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
            if inf['kind'] == 'exact':
                items.append(('new', i, C))
        for i, c in enumerate(pre):
            if c['exact']:
                items.append(('pre', i, c['edges']))
        np.random.default_rng(a.seed).shuffle(items)
        items = [(f'{s}{i}', C, None, 0, None) for s, i, C in items]
    elif a.which == 'new_exact_coincident':
        # exact cores whose certificate needs distinct rays: are they realizable with coincident rays?
        for i, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
            if inf['kind'] == 'exact' and not inf.get('exact_coincident'):
                items.append((i, C, None, 0, None))
    rng = np.random.default_rng(a.seed)
    out = {'args': vars(a), 'n_items': len(items), 'results': []}
    t0 = time.time()
    for i, C, r2, stage, act in items:
        if time.time() - t0 > 60 * a.minutes:
            out['stopped_by_time'] = True
            break
        tc = time.time()
        r = rlm.run_core(C, 13, a.starts, rng, a.iters)
        r.update({'index': i, 'track_residual2': r2, 'track_confirm_stage': stage, 'track_active': act,
                  'n_edges': len(C), 'time_s': time.time() - tc})
        r.pop('first_realization_U', None)
        out['results'].append(r)
        d3 = r['best_with_slack_above']['1e-3']
        print(f"core {i}: E={len(C)} P={r['P']} track {r2}  mine best {r['best_res2']:.2e} "
              f"(slack {r['best_slack']:.1e}); best@slack>1e-3 {None if d3 is None else '%.2e' % d3[0]}; "
              f"realizations(track criteria) {r['n_realizations']} distinct-ray {r.get('n_realizations_distinct_rays')}  {r['time_s']:.1f}s", flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)
    out['elapsed_s'] = time.time() - t0
    out['done'] = len(out['results'])
    json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
