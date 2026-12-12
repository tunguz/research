#!/usr/bin/env python3
"""Re-test archived steered-basis cores over the exact admissible Schmidt region.

Pass 1: `starts` random LM starts per core (closed-mode region parametrization,
        stage1_nfev evaluations each); the best `keep` endpoints are checkpointed.
Pass 2: the best `polish` endpoints of each core are continued for polish_nfev
        evaluations; the overall best point is described (state, active
        constraints, ray coincidences) and a verdict is recorded.

Usage:
  python run_cores.py --state ../../../nonmax/results/cegar_P4B11_state.json --m 15 --tag P4B11
  python run_cores.py --state ../../../nonmax/results/cegar_B8_state.json --m 13 --tag B8
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402

BOX = 5.0   # real3.SMAX: archived runs covered g1/g2 <= e^5 and g2/g3 <= e^5 (sorted g)


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def stage1(args):
    k, P, ce, m, seed, nfev = args
    c, z, nf, _ = RR.one_start((P, ce, m, 'closed', seed, nfev))
    return k, seed, c, z, nf


def stage2(args):
    k, P, ce, m, z, nfev = args
    c, z2, nf = RR.polish_one((P, ce, m, 'closed', z, nfev))
    return k, c, z2, nf


def summarize(costs):
    a = np.array(sorted(costs))
    return {'min': float(a[0]), 'q10': float(np.quantile(a, 0.1)), 'median': float(np.median(a)),
            'n_below_1e-8': int(np.sum(a < 1e-8)), 'n_below_1e-12': int(np.sum(a < 1e-12)),
            'n_below_1e-16': int(np.sum(a < 1e-16)), 'n_below_1e-20': int(np.sum(a < 1e-20))}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--state', required=True)
    ap.add_argument('--m', type=int, required=True)
    ap.add_argument('--tag', required=True)
    ap.add_argument('--starts', type=int, default=200)
    ap.add_argument('--stage1-nfev', type=int, default=1200)
    ap.add_argument('--keep', type=int, default=12)
    ap.add_argument('--polish', type=int, default=6)
    ap.add_argument('--polish-nfev', type=int, default=25000)
    ap.add_argument('--workers', type=int, default=8)
    ap.add_argument('--only', default='', help='comma-separated core indices')
    ap.add_argument('--seed0', type=int, default=0)
    a = ap.parse_args()

    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    p1 = os.path.join(HERE, 'results', f'{a.tag}_pass1.json')
    p2 = os.path.join(HERE, 'results', f'{a.tag}_table.json')
    cores = json.load(open(a.state))['cores']
    idx = [int(s) for s in a.only.split(',') if s] or list(range(len(cores)))
    prob = {k: compress([tuple(map(tuple, e)) for e in cores[k]]) for k in idx}

    pass1 = json.load(open(p1)) if os.path.exists(p1) else {}
    todo = [k for k in idx if str(k) not in pass1]
    t0 = time.time()
    with Pool(a.workers) as pool:
        if todo:
            # one big batch, ordered by core so cores finish roughly in order
            jobs = [(k, prob[k][1], prob[k][0], a.m, a.seed0 + 1000 * k + s, a.stage1_nfev)
                    for k in todo for s in range(a.starts)]
            acc = {k: [] for k in todo}
            for k, seed, c, z, nf in pool.imap_unordered(stage1, jobs, chunksize=4):
                acc[k].append((c, seed, None if z is None else z.tolist(), nf))
                if len(acc[k]) == a.starts:
                    rows = sorted(acc[k], key=lambda r: r[0])
                    pass1[str(k)] = {'costs': [r[0] for r in rows], 'seeds': [r[1] for r in rows],
                                     'nfev': [r[3] for r in rows],
                                     'top': [r[2] for r in rows[:a.keep]]}
                    json.dump(pass1, open(p1, 'w'))
                    del acc[k]
                    print(f'[{time.time()-t0:6.0f}s] pass1 core {k} ({len(cores[k])} edges, P={prob[k][1]}): '
                          f'min {rows[0][0]:.2e}, median {np.median([r[0] for r in rows]):.2e}', flush=True)
        table = json.load(open(p2)) if os.path.exists(p2) else {}
        todo2 = [k for k in idx if str(k) not in table]
        jobs = [(k, prob[k][1], prob[k][0], a.m, z, a.polish_nfev)
                for k in todo2 for z in pass1[str(k)]['top'][:a.polish] if z is not None]
        acc = {k: [] for k in todo2}
        need = {k: len([z for z in pass1[str(k)]['top'][:a.polish] if z is not None]) for k in todo2}
        for k, c, z, nf in pool.imap_unordered(stage2, jobs, chunksize=1):
            acc[k].append((c, None if z is None else z, nf))
            if len(acc[k]) < need[k]:
                continue
            P, ce = prob[k][1], prob[k][0]
            pb = RR.Problem(P, ce, a.m, 'closed')
            c1 = pass1[str(k)]['costs'][0]
            z1 = np.array(pass1[str(k)]['top'][0])
            best = min(acc[k], key=lambda r: r[0])
            if best[0] < c1:
                cb, zb, src = best[0], np.asarray(best[1]), 'polish'
            else:
                cb, zb, src = c1, z1, 'stage1'
            d = pb.describe(zb, ce)
            # all polished endpoints: spread of states / costs (is the minimizer location stable?)
            pol = []
            for c, z, nf in sorted(acc[k], key=lambda r: r[0]):
                if z is None:
                    continue
                inf = pb.state_info(np.asarray(z))
                pol.append({'residual2': c, 'amplitudes_s1_1': inf['amplitudes_s1_1'], 'active': inf['active'],
                            'nfev': int(nf)})
            g = np.array([1.0, d['amplitudes_s1_1'][1] ** 2, d['amplitudes_s1_1'][2] ** 2])
            in_box = bool(np.log(g[0] / g[1]) <= BOX + 1e-9 and np.log(g[1] / g[2]) <= BOX + 1e-9)
            ok = bool(cb < RR.TOL and RR.interior(d))
            if ok:
                verdict = 'REALIZABLE in region'
            elif cb < RR.TOL:
                verdict = 'sub-tol only on the excluded triangle edge'
            else:
                verdict = 'not realized (numerical): min residual^2 > 0 over region'
            table[str(k)] = {
                'index': k, 'm': a.m, 'P': P, 'n_edges': len(ce), 'edges_original': cores[k],
                'edges_compressed': ce, 'starts': a.starts, 'stage1_nfev': a.stage1_nfev,
                'polish': need[k], 'polish_nfev': a.polish_nfev,
                'stage1': summarize(pass1[str(k)]['costs']),
                'best_residual2': float(cb), 'best_from': src, 'best': d,
                'minimizer_inside_archived_box': in_box,
                'polished_endpoints': pol, 'realizable_in_region': ok, 'verdict': verdict,
                'z_best': np.asarray(zb).tolist()}
            json.dump(table, open(p2, 'w'))
            print(f'[{time.time()-t0:6.0f}s] core {k}: best {cb:.2e} ({src}) state s=(1,{d["amplitudes_s1_1"][1]:.4f},'
                  f'{d["amplitudes_s1_1"][2]:.4f}) active={d["active"]} dmin={d["min_ray_distance_across_settings"]:.1e} '
                  f'box={in_box} -> {verdict}', flush=True)
    print(f'done {len(table)} cores in {time.time()-t0:.0f}s', flush=True)


if __name__ == '__main__':
    main()
