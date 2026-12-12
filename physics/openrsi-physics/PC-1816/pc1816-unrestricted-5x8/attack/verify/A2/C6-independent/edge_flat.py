#!/usr/bin/env python3
"""Run C: fixed-state minima along the 2m edge s3 = 1/(2m), s2 in [1-h, 1], own code.
Per state: warm start from the track's z_best (vectors only), continuation from the previous
state's best, and RAND random TRF starts.  Usage: python edge_flat.py SRC core[,core] RAND OUT.json
"""
import json, os, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from myfit import FixedStateCore
ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../..'))
TABLE = os.path.join(ROOT, 'attack/state/cores/core_table.json')

if __name__ == '__main__':
    src, ks, nrand, outf = sys.argv[1], [int(k) for k in sys.argv[2].split(',')], int(sys.argv[3]), sys.argv[4]
    rows = {c['index']: c for c in json.load(open(TABLE))['cores'] if c['source'] == src}
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    for k in ks:
        c = rows[k]; core = FixedStateCore(c['edges']); m = c['m']; h = 1.0 / (2 * m)
        zb = np.array(c['z_best'], float)[:core.nx]
        S2 = [1 - h, 0.97, 0.975, 0.98, 0.985, 0.99, 0.995, 1.0]
        rec = {}
        prev = None
        for s2 in S2 + S2[::-1]:          # sweep up then down (continuation both ways)
            g = np.array([1.0, s2 * s2, h * h])
            cands = [core.solve_fixed(g, 0, max_nfev=20000, x0=zb.copy())]
            if prev is not None:
                cands.append(core.solve_fixed(g, 0, max_nfev=20000, x0=prev.copy()))
            if f'{s2:.6f}' not in rec:
                cands += [core.solve_fixed(g, 500000 + 100 * k + s, max_nfev=6000) for s in range(nrand)]
            v, x = min(cands, key=lambda t: t[0])
            key = f'{s2:.6f}'
            rec[key] = min(rec.get(key, np.inf), v)
            prev = x
        out[f'{src}:{k}'] = {'s3': h, 'g3': h * h, 'min_by_s2': rec, 'two_g3^4': 2 * h ** 8, 'two_g3^3': 2 * h ** 6,
                             'g3^2': h ** 4, 'spread_rel': (max(rec.values()) - min(rec.values())) / min(rec.values())}
        json.dump(out, open(outf, 'w'), indent=1)
        print(f'[{time.time()-t0:6.0f}s] {src} {k}: ' + ', '.join(f'{s}:{v:.6e}' for s, v in rec.items())
              + f'  spread {out[f"{src}:{k}"]["spread_rel"]:.2e}', flush=True)
