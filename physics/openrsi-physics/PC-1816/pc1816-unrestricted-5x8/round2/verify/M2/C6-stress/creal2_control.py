#!/usr/bin/env python3
"""Positive control for the TRACK's realizability test (creal2.test, imported read-only): explicitly
realizable 5-setting configurations with a coincidence (built by indep_real.control_instance) must be
reported realizable (residual^2 < 1e-20).  Also checks that creal2 rejects a configuration made
unrealizable by an added contradictory edge (u ~ v coincident and u perp w, v not perp w is not
encodable; instead we add an edge inside a coincidence class, which creal2 must flag as bad)."""
import json
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_real as R  # noqa: E402
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident')
import creal2  # noqa: E402


def main():
    rng = np.random.default_rng(777)
    rows = []
    for k in range(6):
        E, C = R.control_instance(5, rng)
        ok, c, z, pb = creal2.test(5, E, C, starts=12, seed0=50 * k)
        rows.append({'E': len(E), 'C': len(C), 'creal2_realizable': bool(ok), 'creal2_res2': float(c)})
        print(rows[-1], flush=True)
    # negative control: edge inside a coincidence class
    E, C = R.control_instance(5, rng)
    a, b = C[0]
    ok, c, z, pb = creal2.test(5, E + [(a, b)], C, starts=4, seed0=1)
    neg = {'creal2_realizable': bool(ok), 'bad_flag': bool(pb.bad)}
    print('negative', neg)
    json.dump({'positive_controls': rows, 'negative_control': neg,
               'all_positive_detected': all(r['creal2_realizable'] for r in rows)},
              open(os.path.join(HERE, 'creal2_control.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
