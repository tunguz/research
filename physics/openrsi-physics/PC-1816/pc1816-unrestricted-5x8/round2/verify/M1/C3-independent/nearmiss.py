#!/usr/bin/env python3
"""Follow-up of near misses of num_recheck.py (verifier C3): restart the best start of a core and continue the
bounded trf optimisation in stages, logging the max normalised residual, orthonormality error and eigenvalue
ratio of G after each stage; then a final unbounded LM polish (log-eigenvalues free).  A genuine realization
shows residuals collapsing to ~1e-15 at a ratio inside the box; a degenerate approach shows slow decay with the
ratio running to the box boundary / growing without bound under the unbounded polish.
usage: nearmiss.py LABEL START_INDEX [RMAX] [STAGES] [extra starts]
"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import num_recheck as N


def metrics(pb, z):
    f = pb.fun(z)
    npair = pb.npair
    res = np.abs(f[:npair] + 1j * f[npair:])
    s = z[-3:]
    return float(res[:pb.nort].max()), float(res[pb.nort:].max()), float(np.exp(s.max() - s.min()))


def main():
    lab, k0 = sys.argv[1], int(sys.argv[2])
    rmax = float(sys.argv[3]) if len(sys.argv) > 3 else float(np.exp(7.0))
    stages = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    c = np.log(rmax) / 2
    st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
    if lab.startswith('prov'):
        E = [tuple(map(tuple, e)) for e in st['provisional'][int(lab[4:])]['blocked']]
    else:
        E = [tuple(map(tuple, e)) for e in st['cores'][int(lab[5:])]]
    ce, P = N.compress(E)
    pb = N.Prob(ce, P, c)
    rng = np.random.default_rng(900001 + k0)
    z = pb.start(rng)
    lb = np.full(pb.nvar, -np.inf); ub = np.full(pb.nvar, np.inf)
    lb[-3:] = -c; ub[-3:] = c
    z[-3:] = np.clip(z[-3:], -c + 1e-9, c - 1e-9)
    hist = []
    for stg in range(stages):
        r = least_squares(pb.fun, z, jac=pb.jac, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15,
                          gtol=1e-15, max_nfev=600, x_scale='jac')
        z = r.x
        o, e, ra = metrics(pb, z)
        hist.append({'stage': stg, 'ort': o, 'edge': e, 'ratio': ra, 's': z[-3:].tolist()})
        print(json.dumps(hist[-1]), flush=True)
        if max(o, e) < 1e-12:
            break
    # unbounded trf polish (s free; 'lm' needs #residuals >= #variables)
    r = least_squares(pb.fun, z, jac=pb.jac, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=6000,
                      x_scale='jac')
    o, e, ra = metrics(pb, r.x)
    pol = {'polish_ort': o, 'polish_edge': e, 'polish_ratio': ra, 's': r.x[-3:].tolist()}
    print(json.dumps(pol), flush=True)
    out = os.path.join(N.OUT, f'nearmiss_{lab}_k{k0}_r{int(rmax)}.json')
    json.dump({'label': lab, 'start': k0, 'rmax': rmax, 'stages': hist, 'polish': pol}, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
