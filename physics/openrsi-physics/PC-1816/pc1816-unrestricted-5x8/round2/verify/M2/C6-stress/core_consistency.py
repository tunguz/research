#!/usr/bin/env python3
"""Consistency check (verifier C6-stress): exactly certified cores of the 5x8 branch (N = empty,
so realizability needs only E and C) must NOT be numerically realizable.  Random sample, independent
solver (indep_real.py, box |s| <= 7).  A residual^2 < 1e-20 at interior s would expose a soundness
bug in the certificates/checker.  Numerical only."""
import json
import os
import random
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_real as R  # noqa: E402

STATE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident/runs/P5B8_branchC_final.json'


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    starts = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    budget = float(sys.argv[3]) if len(sys.argv) > 3 else 600
    st = json.load(open(STATE))
    idx = [k for k, c in enumerate(st['cores']) if not c['N']]
    rnd = random.Random(2026)
    sample = rnd.sample(idx, min(n, len(idx)))
    out = {'sample_size': len(sample), 'starts': starts, 'rows': []}
    T0 = time.time()
    fn = os.path.join(HERE, 'core_consistency.json')
    for k in sample:
        if time.time() - T0 > budget:
            out['stopped'] = 'budget'
            break
        c = st['cores'][k]
        E = [tuple(map(tuple, p)) for p in c['E']]
        C = [tuple(map(tuple, p)) for p in c['C']]
        t = time.time()
        r = R.test(5, E, C, starts=starts, seed=k)
        r.update({'core': k, 'E': len(E), 'C': len(C), 'seconds': round(time.time() - t, 1)})
        out['rows'].append(r)
        print(json.dumps(r), flush=True)
        json.dump(out, open(fn, 'w'), indent=1)
    rows = [r for r in out['rows'] if not r.get('bad')]
    out['summary'] = {'tested': len(out['rows']), 'bad_structure': sum(1 for r in out['rows'] if r.get('bad')),
                      'realizable_interior': sum(1 for r in rows if r['res2'] < 1e-20 and not r['at_bound']),
                      'min_res2': min((r['res2'] for r in rows), default=None),
                      'at_bound': sum(1 for r in rows if r['at_bound'])}
    json.dump(out, open(fn, 'w'), indent=1)
    print(json.dumps(out['summary']))


if __name__ == '__main__':
    main()
