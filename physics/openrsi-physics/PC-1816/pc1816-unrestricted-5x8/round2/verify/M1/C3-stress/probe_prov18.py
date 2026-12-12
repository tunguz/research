#!/usr/bin/env python3
"""Deeper numerical probe of provisional core 18 (admissible-region floor 7.3e-12 at an interior ratio 373):
long LM runs in the exact admissible parametrisation (ratio <= 676) and in real3's SMAX-7 box; reports the
residual trajectory, the best G and the largest overlap between rays of different settings."""
import json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from admissible_check import make_problem, M1, U  # noqa
import numpy as np
from scipy.optimize import least_squares
import cegar as CG
import real3 as R3

K = int(sys.argv[1]) if len(sys.argv) > 1 else 18
st = json.load(open(os.path.join(M1, 'state_5x8_final.json')))
E = U.edges_from_json(st['provisional'][K]['blocked'])
ce, Pc, _ = CG.compress(E)
AP = make_problem(R3, np.log(676.0))
out = {'prov': K, 'edges': len(ce), 'settings': Pc, 'runs': []}

def overlap(V):
    mx = 0.0
    for x in range(Pc):
        for y in range(x + 1, Pc):
            for i in range(3):
                for j in range(3):
                    a, b = V[3 * x + i], V[3 * y + j]
                    mx = max(mx, abs(np.vdot(a, b)) / (np.linalg.norm(a) * np.linalg.norm(b)))
    return float(mx)

t0 = time.time()
for mode in ('admissible', 'box7'):
    R3.SMAX = 7.0
    pb = AP(Pc, ce) if mode == 'admissible' else R3.Problem(Pc, ce)
    for s in range(10):
        z = pb.start(np.random.default_rng(100 + s))
        traj = []
        for stage in range(6):
            r = least_squares(pb.fun, z, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=2500)
            z = r.x
            traj.append(float(2 * r.cost))
        V, g, _ = pb.split(z)
        rec = {'mode': mode, 'seed': 100 + s, 'traj': traj, 'g': [float(x) for x in g],
               'ratio': float(g.max() / g.min()), 'max_cross_overlap': overlap(V)}
        out['runs'].append(rec)
        print(json.dumps(rec), flush=True)
out['seconds'] = round(time.time() - t0, 1)
json.dump(out, open(os.path.join(HERE, f'probe_prov{K}.json'), 'w'), indent=1)
