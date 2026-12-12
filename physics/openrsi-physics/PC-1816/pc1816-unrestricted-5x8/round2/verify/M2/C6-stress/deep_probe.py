#!/usr/bin/env python3
"""Deep numerical probe of single open candidates (verifier C6-stress).
(1) admissible region only: WLOG s0 = 0 is the smallest exponent, s1, s2 in [0, ln(4 m^2)], m = 13
    (eigenvalue ratio of G at most 676, the state condition s1 <= 2 m s3 squared);
(2) symmetric boxes |s1|, |s2| <= S for growing S (degenerate-limit signature).
Numerical only."""
import json
import math
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_real as R  # noqa: E402

STATE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident/runs/P5B8_branchC_final.json'


def run_box(pb, lo_s, hi_s, starts, seed, max_nfev=4000):
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    for k in range(starts):
        z0 = pb.start(rng)
        z0[-2:] = rng.uniform(lo_s, hi_s, size=2)
        lo = np.full(pb.n, -np.inf)
        hi = np.full(pb.n, np.inf)
        lo[-2:], hi[-2:] = lo_s, hi_s
        try:
            r = least_squares(pb.fun, z0, jac=pb.jac, bounds=(lo, hi), method='trf',
                              ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        except Exception:  # noqa: BLE001
            continue
        c = float(np.sum(r.fun ** 2))
        if c < best[0]:
            best = (c, r.x)
        if c < 1e-24:
            break
    c, z = best
    s = z[-2:]
    return {'res2': c, 's12': [float(t) for t in s],
            'at_bound': bool(np.any(np.abs(s - lo_s) < 1e-6) or np.any(np.abs(s - hi_s) < 1e-6)),
            'starts_run': k + 1}


def main():
    ids = [int(t) for t in sys.argv[1].split(',')]
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    st = json.load(open(STATE))
    out = {}
    fn = os.path.join(HERE, 'deep_probe.json')
    if os.path.exists(fn):
        out = json.load(open(fn))
    smax_adm = math.log(4 * 13 ** 2)
    for oi in ids:
        o = st['open'][oi]
        E = [tuple(map(tuple, p)) for p in o['blocked']['E']]
        C = [tuple(map(tuple, p)) for p in o['blocked']['C']]
        row = {'open_index': oi, 'it': o['it'], 'E': len(E), 'C': len(C), 'track_numerics': o.get('numerics')}
        t = time.time()
        pb = R.Prob(5, E, C, S=smax_adm)
        row['admissible'] = run_box(pb, 0.0, smax_adm, starts, 11 + oi)
        row['admissible']['bound'] = smax_adm
        print(oi, 'admissible', row['admissible'], flush=True)
        row['sym'] = {}
        for S in (5.0, 7.0, 9.0, 11.0, 14.0):
            pb = R.Prob(5, E, C, S=S)
            row['sym'][str(S)] = run_box(pb, -S, S, max(8, starts // 2), 23 + oi)
            print(oi, 'S', S, row['sym'][str(S)], flush=True)
        row['seconds'] = round(time.time() - t, 1)
        out[str(oi)] = row
        json.dump(out, open(fn, 'w'), indent=1)


if __name__ == '__main__':
    main()
