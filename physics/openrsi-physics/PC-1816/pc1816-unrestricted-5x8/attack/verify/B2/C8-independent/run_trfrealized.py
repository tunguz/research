#!/usr/bin/env python3
"""Re-check with the second method (trf, hard bounds |l|<=7, 16 starts, stop at first realization) every
single-edge deletion that stage A (lm) realized.  usage: run_trfrealized.py STATE OUT --shard i --nshards n"""
import argparse, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_real import run_task, edges_from_json

ap = argparse.ArgumentParser()
ap.add_argument('state'); ap.add_argument('out')
ap.add_argument('--shard', type=int, default=0); ap.add_argument('--nshards', type=int, default=1)
a = ap.parse_args()
cores = [edges_from_json(C) for C in json.load(open(a.state))['cores']]
real = sorted({(r['core'], r['drop']) for r in map(json.loads, open(os.path.join(HERE, 'stageA.jsonl')))
               if r['kind'] == 'drop' and r['realizable']})
tasks = [t for n, t in enumerate(real) if n % a.nshards == a.shard]
t0 = time.time()
with open(a.out, 'a') as f:
    for n, (k, d) in enumerate(tasks):
        C = cores[k]
        row = run_task(('drop', k, d, 7.0, 'trf', 16, True, [e for e in C if e != C[d]]))
        f.write(json.dumps(row) + '\n'); f.flush()
        if (n + 1) % 10 == 0:
            print(f'[{time.time()-t0:5.0f}s] {n+1}/{len(tasks)}', flush=True)
print('done', len(tasks), flush=True)
