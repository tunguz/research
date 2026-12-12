#!/usr/bin/env python3
"""Driver: positive controls, then the independent realizability test on open candidates of the
M2 5x8 branch (the 14 never tested, then the lowest-residual tested ones).  Checkpoints JSON."""
import json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_real as R

STATE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident/runs/P5B8_branchC_final.json'

def main():
    out_fn = os.path.join(HERE, 'indep_real_results.json')
    starts = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    budget = float(sys.argv[2]) if len(sys.argv) > 2 else 2100
    T0 = time.time()
    res = {'controls': [], 'candidates': [], 'starts': starts, 'S': 7.0, 'tol': 1e-20}
    rng = np.random.default_rng(12345)
    for k in range(4):
        E, C = R.control_instance(5, rng)
        t = time.time()
        r = R.test(5, E, C, starts=10, seed=100 + k)
        r.update({'E': len(E), 'C': len(C), 'seconds': round(time.time() - t, 1)})
        res['controls'].append(r)
        print('control', json.dumps(r), flush=True)
    st = json.load(open(STATE))
    opens = st['open']
    untested = [o for o in opens if not o.get('numerics')]
    tested = sorted([o for o in opens if o.get('numerics')], key=lambda o: o['numerics']['residual2'])
    order = untested + tested
    for o in order:
        if time.time() - T0 > budget:
            res['stopped'] = 'budget'
            break
        E = [tuple(map(tuple, p)) for p in o['blocked']['E']]
        C = [tuple(map(tuple, p)) for p in o['blocked']['C']]
        t = time.time()
        r = R.test(5, E, C, starts=starts, seed=7000 + o['index'])
        r.update({'open_index': o['index'], 'it': o['it'], 'E': len(E), 'C': len(C),
                  'track_res2': (o.get('numerics') or {}).get('residual2'), 'seconds': round(time.time() - t, 1)})
        res['candidates'].append(r)
        print('cand', json.dumps(r), flush=True)
        json.dump(res, open(out_fn + '.tmp', 'w'), indent=1)
        os.replace(out_fn + '.tmp', out_fn)
    res['elapsed'] = round(time.time() - T0, 1)
    json.dump(res, open(out_fn, 'w'), indent=1)

if __name__ == '__main__':
    main()
