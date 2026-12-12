#!/usr/bin/env python3
"""Compare the reproduction run of lb7.py (repro_lb7_pass1.jsonl) with E2's
stored results/lb7_pass1.jsonl.  Output compare_repro.json"""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results'
S = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(E2, 'lb7_pass1.jsonl'))}
R = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(HERE, 'repro_lb7_pass1.jsonl'))}
common = sorted(set(S) & set(R))
diffs = []
for k in common:
    a, b = S[k]['lb'], R[k]['lb']
    if abs(a - b) > 1e-9:
        diffs.append([list(k), a, b, S[k]['tries'][-1]['status'], R[k]['tries'][-1]['status'],
                      S[k]['tries'][-1]['iters'], R[k]['tries'][-1]['iters']])
above = [k for k in common if R[k]['lb'] > 6 + 1e-6]
out = {'stored': len(S), 'reproduced': len(R), 'common': len(common),
       'repro_above6': len(above), 'repro_min_above6': min(R[k]['lb'] for k in above) if above else None,
       'repro_argmin': list(min(above, key=lambda k: R[k]['lb'])) if above else None,
       'repro_below6': [[list(k), R[k]['lb'], R[k]['tries'][-1]['status'], R[k]['tries'][-1]['iters']] for k in common if R[k]['lb'] <= 6 + 1e-6],
       'n_lb_differences': len(diffs), 'lb_differences': diffs,
       'identical_except_listed': True}
json.dump(out, open(os.path.join(HERE, 'compare_repro.json'), 'w'), indent=1)
print(json.dumps(out, indent=1))
