#!/usr/bin/env python3
"""Are this track's numerical cores realizable OUTSIDE the admissible Schmidt region?

Each numerical core (blocked because the region realizer found no realization with
s1 < s2 + s3 and s1 <= 2 m s3) is re-tested with the archived realizer nonmax/real3.py,
whose state box G = diag(1, e^{t1}, e^{t2}), |t| <= 5, ignores both conditions.  A core
realized there (squared residual < real3.TOL = 1e-20) is reported with its Schmidt
amplitudes, its triangle slack s2 + s3 - s1 and its ratio s1/s3: such a core is blocked
only because of the spectral conditions, so no certificate valid for every
positive-definite metric (e.g. metric-power) can exist for it.

Usage: python -B outside_region.py results/state.json --out results/outside_region.json
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from cegar5x8 import CG, Pool, np  # noqa: E402
import real3 as R3  # noqa: E402  (archived, read-only; path set up by cegar5x8)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--starts', type=int, default=28)
    ap.add_argument('--workers', type=int, default=7)
    ap.add_argument('--max', type=int, default=10 ** 6)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    sel = [(k, C) for k, (C, i) in enumerate(zip(st['cores'], st['core_info'])) if i['kind'] != 'exact'][:a.max]
    rows = []
    t0 = time.time()
    with Pool(a.workers) as pool:
        for k, C in sel:
            ce, Pc, _ = CG.compress([tuple(map(tuple, e)) for e in C])
            ok, c, z = R3.test(ce, Pc, pool, a.starts, seed0=55_000 + 100 * k)
            row = {'core': k, 'n_edges': len(C), 'settings': Pc, 'realized_in_real3_box': bool(ok), 'residual2': float(c)}
            if z is not None:
                U, g, _ = R3.unpack(z, Pc)
                s = np.sort(np.sqrt(g))[::-1]
                s = s / s[0]
                row.update({'amplitudes_s1_1': s.tolist(), 'triangle_slack': float(s[1] + s[2] - 1),
                            's1/s3': float(1 / s[2])})
            rows.append(row)
            print(json.dumps(row), flush=True)
    real = [r for r in rows if r['realized_in_real3_box']]
    out = {'tested': len(rows), 'realized_outside_region': len(real),
           'realized_violating_triangle': sum(r['triangle_slack'] < 0 for r in real),
           'realized_violating_2m_only': sum(r['triangle_slack'] >= 0 and r['s1/s3'] > 26 for r in real),
           'realized_inside_region (should be 0)': sum(r['triangle_slack'] > 0 and r['s1/s3'] <= 26 for r in real),
           'time_s': time.time() - t0, 'starts': a.starts, 'real3_SMAX': R3.SMAX, 'real3_TOL': R3.TOL, 'rows': rows}
    json.dump(out, open(a.out, 'w'), indent=1)
    print({k: v for k, v in out.items() if k != 'rows'})


if __name__ == '__main__':
    main()
