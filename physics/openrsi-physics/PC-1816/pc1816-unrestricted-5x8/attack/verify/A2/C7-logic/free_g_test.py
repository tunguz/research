#!/usr/bin/env python3
"""Non-vacuous agreement test between the metric-power certificates and the numerics.

The in-region cross-check of summarize_tables.py can only fail if some core is reported
realizable; none is, so it is vacuous.  Here the same residual system (region_real.Problem,
imported read-only) is minimized with the state FREE over all positive diagonal G
(G = diag(1, e^{T sin a}, e^{T sin b}), |log g_i/g_1| <= T), where the certificates still
apply (they hold for every Hermitian positive-definite K) but realizations are possible:

  (A) the certified (coincident-allowed) cores themselves: an exact realization at a G that
      is NOT at the |log g| = T bound would contradict the certificate;
  (B) the distinct-only certified cores: any realization must have coincident rays;
  (C) every single-edge deletion of each certified (coincident) core: the checker is re-run on
      the subgraph, and the numerics look for realizations.  A realized subgraph that the
      checker certifies impossible would be a contradiction; realized + uncertified subgraphs
      are positive (non-vacuous) agreement instances.

Realization criterion: residual^2 < 1e-24 with max |log g_i/g_1| < T - 0.5.
Writes free_g_results.json (checkpointed) in this folder.
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
OUT = os.path.join(ROOT, 'attack/verify/A2/C7-logic')
sys.path.insert(0, os.path.join(ROOT, 'followup'))
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
import check_metric_power_cores as MP  # noqa: E402
import region_real as RR  # noqa: E402

T = 10.0
REAL_TOL = 1e-24
SRC = {'4x11': (os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json'), 4),
       '5x8': (os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json'), 5)}


class FreeRegion:
    mode = 'closed'

    def __init__(self, T):
        self.T = T

    def state(self, t):
        a, b = t[0], t[1]
        la, lb = self.T * np.sin(a), self.T * np.sin(b)
        g = np.array([1.0, np.exp(la), np.exp(lb)])
        dg = np.zeros((2, 3))
        dg[0, 1] = g[1] * self.T * np.cos(a)
        dg[1, 2] = g[2] * self.T * np.cos(b)
        return g, dg

    def random_t(self, rng):
        # log-ratios uniform in [-T/2, T/2] at the start
        return np.arcsin(rng.uniform(-0.5, 0.5, size=2))

    def info(self, t):
        g, _ = self.state(t)
        lg = np.log(g)
        return {'log_g': lg.tolist(), 'max_abs_log_ratio': float(np.max(lg) - np.min(lg)),
                'max_abs_log_g_rel_g1': float(np.max(np.abs(lg[1:]))),
                'at_bound': bool(np.max(np.abs(lg[1:])) > self.T - 0.5)}


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def make_problem(P, ce):
    pb = RR.Problem(P, ce, 15, 'closed')
    pb.region = FreeRegion(T)
    return pb


def run_graph(args):
    key, edges, starts, nfev, seed0 = args
    ce, P = compress([tuple(map(tuple, e)) for e in edges])
    pb = make_problem(P, ce)
    rng = np.random.default_rng(seed0)
    best = (np.inf, None)
    n_done = 0
    realized = None
    for s in range(starts):
        z0 = pb.start(rng)
        try:
            res = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                                max_nfev=nfev)
        except Exception:
            continue
        n_done += 1
        c = pb.cost(res.x)
        if c < best[0]:
            best = (c, res.x)
        inf = pb.state_info(res.x)
        if c < REAL_TOL and not inf['at_bound']:
            realized = (c, res.x)
            break
    c, z = realized if realized is not None else best
    out = {'key': key, 'P': P, 'n_edges': len(ce), 'starts_run': n_done, 'best_residual2': float(c),
           'realized': realized is not None}
    if z is not None:
        d = pb.describe(z, ce)
        out.update({k: d[k] for k in ('log_g', 'max_abs_log_g_rel_g1', 'at_bound', 'min_ray_distance_across_settings',
                                       'closest_rays', 'max_edge_residual_after_polar', 'max_orthonormality_defect')})
    return out


def main():
    jobs = []
    meta = {}
    for shape, (path, P) in SRC.items():
        cores = json.load(open(path))['cores']
        for k, core in enumerate(cores):
            cd = MP.find_obstruction(P, core, 4, True) is not None
            cc = MP.find_obstruction(P, core, 4, False) is not None
            if not cd:
                continue
            key = f'{shape}:{k}:full'
            meta[key] = {'shape': shape, 'core': k, 'deleted_edge': None, 'cert_distinct': cd, 'cert_coincident': cc}
            jobs.append((key, core, 40, 2500, 7000 + 100 * k + (0 if shape == '4x11' else 50000)))
            if not cc:
                continue
            for e in range(len(core)):
                sub = core[:e] + core[e + 1:]
                key = f'{shape}:{k}:del{e}'
                meta[key] = {'shape': shape, 'core': k, 'deleted_edge': e,
                             'cert_distinct': MP.find_obstruction(P, sub, 4, True) is not None,
                             'cert_coincident': MP.find_obstruction(P, sub, 4, False) is not None}
                jobs.append((key, sub, 25, 2000, 9000 + 100 * k + e + (0 if shape == '4x11' else 50000)))
    fn = os.path.join(OUT, 'free_g_results.json')
    done = json.load(open(fn)) if os.path.exists(fn) else {}
    jobs = [j for j in jobs if j[0] not in done]
    # full cores first, then subgraphs
    jobs.sort(key=lambda j: (0 if j[0].endswith('full') else 1, j[0]))
    print(f'{len(jobs)} graphs to run (T={T}, realization: res2<{REAL_TOL} off the bound)', flush=True)
    t0 = time.time()
    with Pool(2) as pool:
        for out in pool.imap_unordered(run_graph, jobs, chunksize=1):
            out.update(meta[out['key']])
            done[out['key']] = out
            json.dump(done, open(fn, 'w'), indent=1)
            flag = ''
            if out['realized'] and out['cert_coincident']:
                flag = '  <<< CONTRADICTION (coincident certificate)'
            elif out['realized'] and out['cert_distinct'] and out.get('min_ray_distance_across_settings', 1) > 1e-6:
                flag = '  <<< CONTRADICTION (distinct certificate, distinct rays)'
            print(f'[{time.time()-t0:6.0f}s] {out["key"]}: res2={out["best_residual2"]:.2e} realized={out["realized"]} '
                  f'logg={np.round(out.get("log_g", [np.nan]), 2).tolist()} bound={out.get("at_bound")} '
                  f'dmin={out.get("min_ray_distance_across_settings", np.nan):.1e} cert(d/c)='
                  f'{int(out["cert_distinct"])}/{int(out["cert_coincident"])}{flag}', flush=True)
    print('done', flush=True)


if __name__ == '__main__':
    main()
