#!/usr/bin/env python3
"""Triangle-edge scan (my realizer): least residual at fixed states (1, 1 - s3 + delta, s3) for the
low-residual tail of the numerical cores.  If f(delta=0) ~ 0 and f grows like delta^2, the core
degenerates at the (excluded, full-rank) triangle edge s1 = s2 + s3, not as s3 -> 0."""
import json, math, os, sys, time
import numpy as np
import myreal as M
from corner_scan import minres, ST


def main():
    cores = [int(x) for x in sys.argv[1].split(',')]
    outp = sys.argv[2]
    st = json.load(open(ST))
    info = st['core_info']
    out = json.load(open(outp)) if os.path.exists(outp) else {}
    t0 = time.time()
    for k in cores:
        if str(k) in out:
            continue
        ce, Pc, _ = M.compress([tuple(map(tuple, e)) for e in st['cores'][k]])
        rows = []
        for s3 in (1 / 26, 0.05):
            for d in (0.0, 1e-3, 1e-5):
                f = minres(Pc, ce, 1 - s3 + d, s3, 6, 10 * k + int(1e6 * d) + int(1000 * s3), pn=30000)
                rows.append({'s3': s3, 'delta': d, 'f': f, 'f/delta^2': (f / d ** 2) if d > 0 else None})
        out[str(k)] = {'reported_residual2': info[k]['residual2'], 'reported_active': info[k].get('active'),
                       'reported_state': info[k]['state'], 'rows': rows}
        json.dump(out, open(outp + '.tmp', 'w'), indent=1)
        os.replace(outp + '.tmp', outp)
        print(f'[{time.time()-t0:5.0f}s] core {k} rep {info[k]["residual2"]:.2e} {info[k].get("active")}: ' +
              ' | '.join(f's3={r["s3"]:.4f} d={r["delta"]:g}: {r["f"]:.2e}' for r in rows), flush=True)


if __name__ == '__main__':
    main()
