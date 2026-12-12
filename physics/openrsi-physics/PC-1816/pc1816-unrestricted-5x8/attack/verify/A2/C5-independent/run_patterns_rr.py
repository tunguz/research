#!/usr/bin/env python3
"""C5 independent check, part 3 (NUMERICAL): region_real.test (object under test) on the patterns
of nonmax/test_real2.py, fresh seeds, both modes, m = 13 and 15; every returned z is re-verified
with MY residual (indep_residual.my_residual) and MY state map; per-start statistics from
Problem.solve; API functions (describe, unpack, switch_mode, interior_retry) and the
'sub-tol point on the triangle edge -> interior retry' branch of test() are exercised with
hand-made exact realizations (a fake pool feeds the edge point to test()).
Pool size 1 (CPU cap)."""
import json
import os
import sys
import time

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
from multiprocessing import Pool  # noqa: E402

import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
import region_real as RR  # noqa: E402
from indep_residual import my_residual, my_state  # noqa: E402

CASES = [  # copied from nonmax/test_real2.py
    ('8-edge core (expect no)', [((0, 1), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (2, 0)), ((0, 2), (2, 1)),
                                 ((1, 0), (2, 0)), ((1, 0), (2, 2)), ((1, 1), (2, 1)), ((1, 1), (2, 2))], 3),
    ('perfect matching (expect yes)', [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2))], 2),
    ('5-edge path (expect yes)', [((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 1)),
                                  ((0, 2), (1, 2))], 2),
    ('triangle (expect yes)', [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 0), (2, 0))], 3),
]


def my_slack(z, m, mode, nv):
    g = my_state(z[6 * nv], z[6 * nv + 1], m, mode)
    s = np.sqrt(g)
    return float(s[1] + s[2] - s[0]), float(s[2] - s[0] / (2 * m)), s.tolist()


class FakePool:
    def __init__(self, items):
        self.items = items

    def imap_unordered(self, fn, jobs, chunksize=1):
        if fn is RR.one_start:
            for it in self.items:
                yield it
        else:
            for j in jobs:
                yield fn(j)


def crafted(P, kind, m, mode, b_edge=True):
    """Exact realizations valid at EVERY diagonal G (coincident rays), state put on the triangle edge."""
    pb = RR.Problem(P, [], m, mode)
    nv = pb.nvec
    I3 = np.eye(3)
    if kind == 'matching':
        V = [I3[0], I3[1], I3[2], I3[1], I3[2], I3[0]]
    else:  # triangle: (0,0)=e0, (1,0)=e1, (2,0)=e2
        V = [I3[0], I3[1], I3[2], I3[1], I3[2], I3[0], I3[2], I3[0], I3[1]]
    V = np.array(V, complex)
    t = pb.region.params(0.3, 0.0 if mode == 'closed' else 1e-12)
    return np.concatenate([V.real.ravel(), V.imag.ravel(), t])


def main():
    out = {'test_runs': [], 'per_start': [], 'api': {}}
    t00 = time.time()
    with Pool(1) as pool:
        for name, E, P in CASES:
            for m in (13, 15):
                for mode in ('closed', 'open'):
                    for seed0 in (5000, 9000):
                        t0 = time.time()
                        ok, c, z = RR.test(E, P, pool, starts=16, m=m, seed0=seed0, mode=mode,
                                           max_nfev=1500, polish=2, polish_nfev=8000)
                        nv = 3 * P
                        mine = float(np.sum(my_residual(np.asarray(z), P, E, m, mode) ** 2))
                        tri, bnd, s = my_slack(np.asarray(z), m, mode, nv)
                        inf = RR.Problem(P, E, m, mode).describe(np.asarray(z), E)
                        rec = dict(case=name, m=m, mode=mode, seed0=seed0, ok=ok, cost=c, my_cost=mine,
                                   my_triangle_slack=tri, my_2m_slack=bnd, amplitudes=s,
                                   active=inf['active'], dmin=inf['min_ray_distance_across_settings'],
                                   polar_edge_res=inf['max_edge_residual_after_polar'], sec=time.time() - t0)
                        out['test_runs'].append(rec)
                        print(json.dumps(rec), flush=True)
        # per-start statistics (12 seeds each), both modes, m=13, direct Problem.solve
        for name, E, P in CASES:
            for mode in ('closed', 'open'):
                pb = RR.Problem(P, E, 13, mode)
                n_int, costs = 0, []
                for sd in range(700, 712):
                    c, z, nf = pb.solve(sd, 1500)
                    costs.append(c)
                    if c < RR.TOL and pb.state_info(z)['triangle_slack'] > RR.INTERIOR:
                        n_int += 1
                rec = dict(case=name, mode=mode, interior_subtol=n_int, of=12, min_cost=min(costs),
                           max_cost=max(costs))
                out['per_start'].append(rec)
                print(json.dumps(rec), flush=True)
        # API: switch_mode round trip
        rng = np.random.default_rng(3)
        errs = []
        for _ in range(200):
            pb = RR.Problem(3, [], 15, 'closed')
            z = pb.start(rng)
            z2 = RR.switch_mode(RR.switch_mode(z, pb.nvec, 15, 'closed', 'open'), pb.nvec, 15, 'open', 'closed')
            g1 = my_state(z[-2], z[-1], 15, 'closed')
            g2 = my_state(z2[-2], z2[-1], 15, 'closed')
            if pb.region.uv(z[-2:])[1] > 1e-12:
                errs.append(float(np.max(np.abs(g1 - g2))))
        out['api']['switch_mode_roundtrip_max_state_err'] = max(errs)
        U, g, Lv = RR.unpack(z, 3, 15, 'closed')
        out['api']['unpack_shapes'] = [list(U.shape), list(g.shape), list(Lv.shape)]
        out['api']['unpack_g_matches_mine'] = float(np.max(np.abs(g - my_state(z[-2], z[-1], 15, 'closed'))))
        # interior_retry and the edge branch of test(), on exact edge realizations
        for kind, P, E in (('matching', 2, CASES[1][1]), ('triangle', 3, CASES[3][1])):
            for mode in ('closed', 'open'):
                ze = crafted(P, kind, 15, mode)
                pbm = RR.Problem(P, E, 15, mode)
                c0 = pbm.cost(ze)
                tri0 = pbm.state_info(ze)['triangle_slack']
                zc = ze if mode == 'closed' else RR.switch_mode(ze, pbm.nvec, 15, 'open', 'closed')
                rr = RR.interior_retry(P, E, 15, zc, None, 3000)
                rec = dict(kind=kind, mode=mode, edge_cost=c0, edge_slack=tri0)
                if rr is not None:
                    c1, z1 = rr
                    rec.update(retry_cost=c1, retry_my_cost=float(np.sum(my_residual(z1, P, E, 15, 'closed') ** 2)),
                               retry_my_slack=my_slack(z1, 15, 'closed', 3 * P)[0])
                else:
                    rec['retry'] = None
                # fake pool: the only start returns the edge realization
                fp = FakePool([(c0, ze, 0, 0)])
                ok, c, z = RR.test(E, P, fp, starts=1, m=15, mode=mode, polish=0, polish_nfev=3000)
                rec.update(test_ok=ok, test_cost=c,
                           test_my_slack=my_slack(np.asarray(z), 15, mode, 3 * P)[0],
                           test_my_cost=float(np.sum(my_residual(np.asarray(z), P, E, 15, mode) ** 2)))
                # sorting quirk: an edge sub-tol result with LOWER cost arrives before an interior one
                zi = np.array(ze)
                nv = 3 * P
                zi[6 * nv:6 * nv + 2] = pbm.region.params(0.3, 0.5)
                ci = pbm.cost(zi)
                fp2 = FakePool([(0.0, ze, 0, 0), (max(ci, 1e-40), zi, 0, 1)])
                ok2, c2, z2 = RR.test(E, P, fp2, starts=2, m=15, mode=mode, polish=0, polish_nfev=3000)
                rec.update(sortquirk_interior_cost=ci, sortquirk_ok=ok2,
                           sortquirk_returned_slack=my_slack(np.asarray(z2), 15, mode, 3 * P)[0])
                out['api'][f'edge_{kind}_{mode}'] = rec
                print(json.dumps(rec), flush=True)
    out['seconds'] = time.time() - t00
    json.dump(out, open(os.path.join(HERE, 'results_patterns_rr.json'), 'w'), indent=1)
    print('done', time.time() - t00)


if __name__ == '__main__':
    main()
