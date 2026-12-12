#!/usr/bin/env python3
"""Run D: g3-continuation from the track's z_best (own TRF, warm starts), s2 fixed (default 1).
Usage: python continuation.py SRC core[,core] OUT.json [s2|corner]"""
import json, os, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from myfit import FixedStateCore
ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../..'))
TABLE = os.path.join(ROOT, 'attack/state/cores/core_table.json')
if __name__ == '__main__':
    src, ks, outf = sys.argv[1], [int(k) for k in sys.argv[2].split(',')], sys.argv[3]
    mode = sys.argv[4] if len(sys.argv) > 4 else '1'
    rows = {c['index']: c for c in json.load(open(TABLE))['cores'] if c['source'] == src}
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    for k in ks:
        c = rows[k]; core = FixedStateCore(c['edges']); h = 1.0 / (2 * c['m'])
        x = np.array(c['z_best'], float)[:core.nx]
        rec = {}
        for s3 in [h, 1/26, 0.05, 1/15, 0.1, 0.15, 0.2]:
            s2 = (1 - s3) if mode == 'corner' else float(mode)
            g = np.array([1.0, s2 * s2, s3 * s3])
            v, x = core.solve_fixed(g, 0, max_nfev=30000, x0=x)
            g3 = s3 * s3
            rec[f'{s3:.10g}'] = {'s2': s2, 'g3': g3, 'min': v, 'r_2g3^3': v / (2 * g3 ** 3), 'r_2g3^4': v / (2 * g3 ** 4),
                                 'r_g3^2': v / g3 ** 2}
            print(f'[{time.time()-t0:5.0f}s] {src} {k} s2={s2:.6f} s3={s3:.6f}: {v:.10e} r3={v/(2*g3**3):.6f} '
                  f'r4={v/(2*g3**4):.6f} r2={v/g3**2:.6f}', flush=True)
        out[f'{src}:{k}:s2={mode}'] = rec
        json.dump(out, open(outf, 'w'), indent=1)
