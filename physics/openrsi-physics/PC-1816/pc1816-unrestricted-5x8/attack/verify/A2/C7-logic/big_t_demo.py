#!/usr/bin/env python3
"""Does the realizer's own criterion (residual^2 < region_real.TOL = 1e-20) 'realize' certified-impossible
cores once the state is allowed to be badly conditioned (outside the admissible region)?
Free diagonal G with |log g_i/g_1| <= T for T in (14, 20); 12 starts x 4000 LM evaluations per core."""
import json, os, sys, time
from multiprocessing import Pool
import numpy as np
from scipy.optimize import least_squares
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import free_g_test as F  # noqa: E402

CASES = [('5x8', 71), ('5x8', 11), ('4x11', 3), ('5x8', 10)]


def run(args):
    shape, k, T, starts, nfev, seed = args
    path, P = F.SRC[shape]
    core = json.load(open(path))['cores'][k]
    cert = F.MP.find_obstruction(P, core, 4, False) is not None
    ce, Pc = F.compress([tuple(map(tuple, e)) for e in core])
    pb = F.RR.Problem(Pc, ce, 15, 'closed')
    pb.region = F.FreeRegion(T)
    rng = np.random.default_rng(seed)
    best = (np.inf, None)
    for s in range(starts):
        z0 = pb.start(rng)
        res = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
        c = pb.cost(res.x)
        if c < best[0]:
            best = (c, res.x)
    c, z = best
    inf = pb.state_info(z)
    return {'shape': shape, 'core': k, 'T': T, 'cert_coincident': cert, 'best_residual2': float(c),
            'below_region_real_TOL_1e-20': bool(c < F.RR.TOL), 'log_g': inf['log_g'], 'at_bound': inf['at_bound']}


if __name__ == '__main__':
    jobs = [(s, k, T, 12, 4000, 500 + 10 * k + int(T)) for T in (14.0, 20.0) for s, k in CASES]
    out = []
    t0 = time.time()
    with Pool(2) as pool:
        for r in pool.imap_unordered(run, jobs):
            out.append(r)
            json.dump(out, open(os.path.join(HERE, 'big_t_demo.json'), 'w'), indent=1)
            print(f'[{time.time()-t0:5.0f}s] {r}', flush=True)
