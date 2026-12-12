#!/usr/bin/env python3
"""Fixed-slack scans for cores whose least residual over the closed region is (near) zero on
the triangle edge.  For each delta the state is restricted to the segment
    s1 = 1, s2 + s3 = 1 + delta, 1 >= s2 >= s3 >= 1/26
(s2 = lo + (hi - lo) sin^2 a, lo = (1 + delta)/2, hi = min(1, 1 + delta - 1/26)), and the
normalized-cosine cost is minimized from many starts (own LM of indep_real.py).
A cost < 1e-24 at some delta > 0 would be a realization strictly inside the region.
Usage: python -B borderline.py STATE --cores 68,342 --out results/borderline.json
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_real as R  # noqa: E402

_orig_state = R.state


def state(theta, mode):
    if isinstance(mode, tuple) and mode[0] == 'slack':
        d = mode[1]
        lo, hi = (1 + d) / 2, min(1.0, 1 + d - R.H)
        a = theta[0]
        s2 = lo + (hi - lo) * np.sin(a) ** 2
        ds2 = (hi - lo) * np.sin(2 * a)
        s3 = 1 + d - s2
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.zeros((2, 3))
        dg[0, 1] = 2 * s2 * ds2
        dg[0, 2] = -2 * s3 * ds2
        return g, dg
    return _orig_state(theta, mode)


R.state = state


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--cores', required=True)
    ap.add_argument('--starts', type=int, default=40)
    ap.add_argument('--deltas', default='0,1e-6,1e-5,1e-4,1e-3,1e-2,3e-2,1e-1')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    out = {}
    if os.path.exists(a.out):
        out = json.load(open(a.out))
    for k in [int(x) for x in a.cores.split(',')]:
        if str(k) in out:
            continue
        core = R.Core([tuple(map(tuple, e)) for e in st['cores'][k]])
        row = {'info_kind': st['core_info'][k]['kind'], 'track_region_residual2': st['core_info'][k].get('residual2'),
               'scan': []}
        for d in [float(x) for x in a.deltas.split(',')]:
            best, n, _ = R.search(core, ('slack', d), a.starts, 5_500_000 + 1000 * k, stop_first=True)
            row['scan'].append({'delta': d, 'best_cost': best['cost'], 'n_realized': n, 'amp': best['amp']})
            print(k, 'delta', d, 'best cost %.3e' % best['cost'], 'realized', n, flush=True)
        out[str(k)] = row
        json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
