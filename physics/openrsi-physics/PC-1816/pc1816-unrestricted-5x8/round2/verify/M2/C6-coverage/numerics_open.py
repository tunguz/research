#!/usr/bin/env python3
"""C6-coverage: numerical realizability (track's creal2, imported read-only) of
 (a) the 14 open candidates of the 5x8 branch that were never tested (12 starts, as the track), and
 (b) a deeper test (--deep starts, different seeds) of the open candidates with the smallest residuals.
Checkpoints after every candidate.  NUMERICAL only.
usage: numerics_open.py OUT.json [--deep 48] [--ndeep 12]"""
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, T)
import creal2  # noqa: E402


def main():
    out_fn = sys.argv[1]
    deep = int(sys.argv[sys.argv.index('--deep') + 1]) if '--deep' in sys.argv else 48
    ndeep = int(sys.argv[sys.argv.index('--ndeep') + 1]) if '--ndeep' in sys.argv else 12
    st = json.load(open(os.path.join(T, 'runs/P5B8_branchC_final.json')))
    res = {'SMAX': creal2.real3.SMAX, 'TOL': creal2.TOL, 'untested': [], 'deep': []}

    def run(o, starts, seed0):
        E = [tuple(map(tuple, p)) for p in o['blocked']['E']]
        C = [tuple(map(tuple, p)) for p in o['blocked']['C']]
        t = time.time()
        ok, c, z, pb = creal2.test(5, E, C, starts=starts, seed0=seed0)
        return {'it': o['it'], 'E': len(E), 'C': len(C), 'starts': starts, 'seed0': seed0,
                'realizable': bool(ok), 'res2': float(c), 'seconds': round(time.time() - t, 1),
                's_at_best': (None if z is None else [float(v) for v in __import__('numpy').log(pb.split(z)[1][1:])])}

    for o in st['open']:
        if o.get('numerics') is None:
            r = run(o, 12, 1000 * o['it'])
            res['untested'].append(r)
            print(json.dumps(r), flush=True)
            json.dump(res, open(out_fn, 'w'), indent=1)
    tested = sorted((o for o in st['open'] if o.get('numerics') is not None), key=lambda o: o['numerics']['residual2'])
    for o in tested[:ndeep]:
        r = run(o, deep, 777777 + 1000 * o['it'])
        r['track_res2'] = o['numerics']['residual2']
        res['deep'].append(r)
        print(json.dumps(r), flush=True)
        json.dump(res, open(out_fn, 'w'), indent=1)
    res['done'] = True
    json.dump(res, open(out_fn, 'w'), indent=1)


if __name__ == '__main__':
    main()
