#!/usr/bin/env python3
"""Run B: fixed-state minima vs s3 on two lines (s2 = 1 and s2 = 1 - s3) for representative cores,
own code, STARTS TRF starts per state.  Tests whether min = 2 g3^3, 2 g3^4, g3^2 exactly.
Usage: python run_scaling.py SRC core[,core..] STARTS OUT.json [s3list]
"""
import json, os, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from myfit import FixedStateCore
from run_group import SRC

if __name__ == '__main__':
    tag, ks, starts, outf = sys.argv[1], [int(k) for k in sys.argv[2].split(',')], int(sys.argv[3]), sys.argv[4]
    S3 = [float(eval(s)) for s in sys.argv[5].split(',')] if len(sys.argv) > 5 else \
        [1/60, 1/30, 1/26, 1/20, 1/15, 0.1, 0.15, 0.2, 0.3]
    path, m = SRC[tag]
    cores = json.load(open(path))['cores']
    out = json.load(open(outf)) if os.path.exists(outf) else {}
    t0 = time.time()
    for k in ks:
        c = FixedStateCore(cores[k])
        rec = out.get(f'{tag}:{k}', {})
        for line in ('s2=1', 's2=1-s3'):
            for s3 in S3:
                key = f'{line}|{s3:.10g}'
                if key in rec:
                    continue
                s2 = 1.0 if line == 's2=1' else 1.0 - s3
                g = np.array([1.0, s2 * s2, s3 * s3])
                vals = [c.solve_fixed(g, 700000 + 1000 * k + s)[0] for s in range(starts)]
                g3 = s3 * s3
                rec[key] = {'s2': s2, 's3': s3, 'g3': g3, 'min': min(vals), 'median': float(np.median(vals)),
                            'ratio_2g3^3': min(vals) / (2 * g3 ** 3), 'ratio_2g3^4': min(vals) / (2 * g3 ** 4),
                            'ratio_g3^2': min(vals) / g3 ** 2}
                out[f'{tag}:{k}'] = rec
                json.dump(out, open(outf, 'w'), indent=1)
                print(f'[{time.time()-t0:6.0f}s] {tag} {k} {key}: min {min(vals):.10e} '
                      f'r3={rec[key]["ratio_2g3^3"]:.6f} r4={rec[key]["ratio_2g3^4"]:.6f} r2={rec[key]["ratio_g3^2"]:.6f}',
                      flush=True)
