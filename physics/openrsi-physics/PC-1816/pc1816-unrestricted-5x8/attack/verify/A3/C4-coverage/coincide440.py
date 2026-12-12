#!/usr/bin/env python3
"""Core 440 of coincident_state.json (blocked numerically by the coincident-ray loop, it 281):
the long-polish near-solution at the in-region state (s2, s3) = (0.99, 1/26) has rays (0,2) and
(2,0) coinciding to 1 - |<u,v>|^2 ~ 2e-12 with squared residual ~ 1.15e-6 x that distance.
Here the coincidence is IMPOSED (phi_(2,0) Hermitian-orthogonal to phi_(0,0) and phi_(0,1)) and the
augmented system is solved by LM over vectors AND the state (region_real closed parametrisation,
m = 13), from the near-solution and from random starts.  A realization counts by A2's criterion:
squared residual of the ORIGINAL system < 1e-20 and triangle slack > 1e-8.  Numerical only.
"""
import json
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
A3 = os.path.join(ROOT, 'attack/state/cegar5x8')
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
import region_real as RR  # noqa: E402

IDX = 440
A_, B_ = (0, 2), (2, 0)        # rays forced to coincide (compressed labels = original, 5 settings used)


def main():
    st = json.load(open(os.path.join(A3, 'results/coincident_state.json')))
    C = st['cores'][IDX]
    parts = sorted({u[0] for e in C for u in e})
    assert parts == [0, 1, 2, 3, 4]
    ce = [tuple(map(tuple, e)) for e in C]
    pb = RR.Problem(5, ce, 13, 'closed')
    nv = pb.nvec
    others = [(A_[0], i) for i in range(3) if i != A_[1]]

    def extra(z):
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        b = V[3 * B_[0] + B_[1]]
        r = []
        for o in others:
            w = np.vdot(V[3 * o[0] + o[1]], b)
            r += [w.real, w.imag]
        return np.array(r)

    def F(z):
        return np.concatenate([pb.fun(z), extra(z)])

    lp = json.load(open(os.path.join(HERE, 'longpolish_440_0.99_0.038461538461538464.json')))
    x0 = np.array(lp['runs'][0]['x'])
    t0 = pb.region.params(1.0, 0.74)          # (s2, s3) = (0.99, 1/26) on the 2m edge
    starts = [np.concatenate([x0, t0])]
    rng = np.random.default_rng(5)
    for k in range(12):
        starts.append(pb.start(rng))
    out = []
    for k, z0 in enumerate(starts):
        r = least_squares(F, z0, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=200000)
        z = r.x
        inf = pb.state_info(z)
        d = pb.describe(z, ce)
        row = {'start': 'near-solution' if k == 0 else f'random {k}', 'aug_cost': float(np.sum(F(z) ** 2)),
               'orig_cost': pb.cost(z), 'state': inf['amplitudes_s1_1'], 'triangle_slack': inf['triangle_slack'],
               'bound_slack_2m': inf['bound_slack_2m'], 'active': inf['active'],
               'realized_by_A2_criterion': bool(pb.cost(z) < RR.TOL and RR.interior(inf)),
               'max_edge_residual_after_polar': d['max_edge_residual_after_polar'],
               'min_ray_dist': d['min_ray_distance_across_settings'], 'closest': d['closest_rays'], 'nfev': int(r.nfev)}
        out.append(row)
        print(json.dumps(row), flush=True)
        if row['realized_by_A2_criterion']:
            json.dump({'row': row, 'z': z.tolist(), 'edges': C}, open(os.path.join(HERE, 'core440_realization.json'), 'w'))
        json.dump(out, open(os.path.join(HERE, 'coincide440.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
