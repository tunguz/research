#!/usr/bin/env python3
"""Stage B driver (single process, no pool; respects the 2-process CPU cap when run twice).

usage: run_stageB.py STATE_JSON OUT_JSONL --part {trfcores,lmscan,trfdrops} [--starts N] [--prev stageA.jsonl]
  trfcores : every core with method trf (hard box bounds |l_j| <= 7, no reparametrisation), N starts
  lmscan   : every core with method lm at S = 5, 9, 11 (N starts each) -> conditioning signature
  trfdrops : every single-edge deletion that stage A (lm, <= 64 starts) left unrealized, trf, N starts,
             stop at the first realization
Uses run_task() of run_real.py (written in this folder, independent of the track's real3.py).
Seeds are derived in run_task from (core, drop, method, S, start) and differ from the track's.
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_real import run_task, edges_from_json  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('out')
    ap.add_argument('--part', required=True, choices=['trfcores', 'lmscan', 'trfdrops'])
    ap.add_argument('--starts', type=int, default=24)
    ap.add_argument('--prev', default=os.path.join(HERE, 'stageA.jsonl'))
    ap.add_argument('--svals', default='5,9,11')
    a = ap.parse_args()
    st = json.load(open(a.state))
    cores = [edges_from_json(C) for C in st['cores']]
    tasks = []
    if a.part == 'trfcores':
        for k, C in enumerate(cores):
            tasks.append(('core', k, -1, 7.0, 'trf', a.starts, False, C))
    elif a.part == 'lmscan':
        for S in [float(s) for s in a.svals.split(',')]:
            for k, C in enumerate(cores):
                tasks.append(('core', k, -1, S, 'lm', a.starts, False, C))
    else:
        unreal = set()
        for line in open(a.prev):
            r = json.loads(line)
            if r['kind'] == 'drop' and not r['realizable']:
                unreal.add((r['core'], r['drop']))
        for (k, d) in sorted(unreal):
            C = cores[k]
            T = [f for f in C if f != C[d]]
            tasks.append(('drop', k, d, 7.0, 'trf', a.starts, True, T))
    t0 = time.time()
    with open(a.out, 'a') as f:
        for n, t in enumerate(tasks):
            row = run_task(t)
            f.write(json.dumps(row) + '\n')
            f.flush()
            print(f'[{time.time() - t0:6.0f}s] {n + 1}/{len(tasks)} {row["kind"]} core {row["core"]} drop {row["drop"]} '
                  f'S {row["S"]} {row["method"]} best {row["best_residual2"]:.2e} real {row["realizable"]}', flush=True)
    print('part', a.part, 'done', len(tasks), flush=True)


if __name__ == '__main__':
    main()
