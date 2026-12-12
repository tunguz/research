"""Probe Astra's archived find_obstruction (followup/, read-only import) on selected cores
with larger power limits, distinct rays on/off."""
import json, sys, time
sys.path.insert(0, '../../../../followup')
from check_metric_power_cores import find_obstruction
st = json.load(open('../../../state/cegar5x8/results/state.json'))
out = {}
for k in [int(x) for x in sys.argv[1].split(',')]:
    C = [tuple(map(tuple, e)) for e in st['cores'][k]]
    parts = sorted({u[0] for e in C for u in e}); mp_ = {p: i for i, p in enumerate(parts)}
    ce = [((mp_[u[0]], u[1]), (mp_[v[0]], v[1])) for u, v in C]
    res = {}
    for dist in (True, False):
        for pl in (4, 6, 8, 10, 12, 16, 20):
            t0 = time.time()
            r = find_obstruction(len(parts), ce, pl, dist)
            res[f'dist={dist},pl={pl}'] = r
            if r: break
    out[k] = {kk: (str(v) if v else None) for kk, v in res.items()}
    print(k, out[k], flush=True)
json.dump(out, open(sys.argv[2], 'w'), indent=1)
