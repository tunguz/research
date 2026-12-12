#!/usr/bin/env python3
"""C6: try exact distinct-ray metric-power certificates (larger power limit, branch depth) on
the cores whose outside realizations all have coincident rays (261, 353), plus controls."""
import json, os, sys, time
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cegar5x8'))
sys.path.insert(1, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction
from branch_metric_power import obstruction
st = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')))
ds = json.load(open('distinct_check.json'))
out = {}
for k in [int(x) for x in sys.argv[1].split(',')]:
    C = [tuple(map(tuple, e)) for e in st['cores'][k]]
    info = st['core_info'][k]
    row = {'edges': st['cores'][k], 'kind': info['kind'], 'n_edges': len(C)}
    for L in (4, 6, 8, 12, 20):
        t0 = time.time()
        r = find_obstruction(5, C, L, True)
        row[f'find_distinct_L{L}'] = r
        row[f'find_coinc_L{L}'] = find_obstruction(5, C, L, False)
    for dep in (1, 2):
        t0 = time.time()
        r, n = obstruction(5, C, L=6, distinct=True, depth=dep, max_branch=40)
        row[f'branch_d{dep}'] = r is not None
        row[f'branch_d{dep}_nodes'] = n
        row[f'branch_d{dep}_time'] = time.time() - t0
    out[k] = row
    print(k, json.dumps({kk: v for kk, v in row.items() if kk != 'edges'}, default=str), flush=True)
json.dump(out, open(sys.argv[2], 'w'), indent=1, default=str)
