#!/usr/bin/env python3
"""C8 stress test, part 1: re-run real3 on the 25 exact cores with the track's seeds (SMAX = 7, 64 starts,
seed0 = 777000, max_nfev = 1000), keep the end point of every start, and report for the best start
  * the raw squared residual (what real3 / numeric_control.py report),
  * the Schmidt parameters s (and |s|/SMAX: 1 means pinned at the bound),
  * a scale-free defect: the largest |cos| between steered vectors that must be orthogonal,
      |phi_u^* G phi_v| / sqrt(phi_u^* G phi_u * phi_v^* G phi_v),
    and the orthonormality defect of Alice's bases.
Then, for the lowest-residual cores, continue LM from the best point at SMAX = 7, 9, 11 (s held fixed
when the bound changes) to see whether the residual keeps falling only as the bound is relaxed
('realizable only as G degenerates') or converges in the interior (which would contradict the
exact certificates).

usage: PYTHONDONTWRITEBYTECODE=1 python rerun_cores.py [--workers 1] [--probe 6] [--nfev-probe 5000]
"""
import argparse
import json
import os
import time

import numpy as np

import c8lib as L


def defects(z, P, edges, smax):
    nvec = 3 * P
    V = (z[:3 * nvec] + 1j * z[3 * nvec:6 * nvec]).reshape(nvec, 3)
    t = z[6 * nvec:6 * nvec + 2]
    s = smax * np.tanh(t)
    g = np.array([1.0, np.exp(s[0]), np.exp(s[1])])
    on = 0.0
    for x in range(P):
        M = V[3 * x:3 * x + 3].T
        on = max(on, float(np.abs(M.conj().T @ M - np.eye(3)).max()))
    cos = 0.0
    raw = 0.0
    for (x, i), (y, j) in edges:
        a, b = V[3 * x + i], V[3 * y + j]
        num = abs(np.sum(np.conj(a) * g * b))
        den = np.sqrt(np.real(np.sum(np.conj(a) * g * a)) * np.real(np.sum(np.conj(b) * g * b)))
        cos = max(cos, float(num / den))
        raw = max(raw, float(num))
    return {'orthonormality_defect': on, 'max_raw_edge_residual': raw, 'max_steered_cos': cos}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--probe', type=int, default=6)
    ap.add_argument('--nfev-probe', type=int, default=5000)
    ap.add_argument('--out', default=os.path.join(L.HERE, 'rerun_cores.json'))
    a = ap.parse_args()
    from multiprocessing import get_context
    st = json.load(open(os.path.join(L.B2, 'state_fresh.json')))
    ref = json.load(open(os.path.join(L.B2, 'numeric_control.json')))
    SMAX = 7.0
    rows = []
    t0 = time.time()
    with get_context('spawn').Pool(a.workers, initializer=L.init_worker, initargs=(SMAX,)) as pool:
        for k, C in enumerate(st['cores']):
            C = L.edges_from_json(C)
            ce, Pc, _ = L.compress(C)
            jobs = [(Pc, ce, 777_000 + j, SMAX, 1000) for j in range(64)]
            res = list(pool.imap_unordered(L.one_seed, jobs))
            res.sort(key=lambda r: r[1])
            seed, c, z = res[0]
            costs = sorted(r[1] for r in res)
            row = {'core': k, 'edges': len(C), 'P': Pc, 'best_seed': seed, 'best_residual2': c,
                   'track_best_residual2': ref['rows'][k]['best_residual2'],
                   'rel_diff_vs_track': abs(c - ref['rows'][k]['best_residual2']) / max(ref['rows'][k]['best_residual2'], 1e-300),
                   'realizable_tol1e-20': bool(c < 1e-20),
                   'n_starts_below_1e-10': int(sum(x < 1e-10 for x in costs)),
                   'median_residual2': float(np.median(costs)),
                   'G': L.gparams(z, SMAX), 'defects': defects(z, Pc, ce, SMAX), 'z_best': [float(v) for v in z]}
            rows.append(row)
            print(f'[{time.time() - t0:6.0f}s] core {k}: best {c:.3e} (track {row["track_best_residual2"]:.3e}) '
                  f'|s|/SMAX={row["G"]["abs_s_over_smax"]} cos={row["defects"]["max_steered_cos"]:.2e}', flush=True)
            with open(a.out, 'w') as f:
                json.dump({'rows': rows}, f, indent=1)
        # continuation probes for the lowest-residual cores
        order = sorted(range(len(rows)), key=lambda k: rows[k]['best_residual2'])[:a.probe]
        probes = []
        for k in order:
            C = L.edges_from_json(st['cores'][k])
            ce, Pc, _ = L.compress(C)
            z = rows[k]['z_best']
            jobs = [(Pc, ce, z, SMAX, s1, a.nfev_probe) for s1 in (7.0, 9.0, 11.0)]
            out = pool.map(L.continue_from, jobs)
            pr = {'core': k, 'start_residual2': rows[k]['best_residual2'], 'steps': []}
            for s1, (c1, z1) in zip((7.0, 9.0, 11.0), out):
                pr['steps'].append({'SMAX': s1, 'nfev': a.nfev_probe, 'residual2': c1, 'G': L.gparams(z1, s1),
                                    'defects': defects(z1, Pc, ce, s1)})
            probes.append(pr)
            print(f'[{time.time() - t0:6.0f}s] probe core {k}: ' + ', '.join(
                f'SMAX {st_["SMAX"]}: {st_["residual2"]:.2e} |s|/SMAX={[round(v, 4) for v in st_["G"]["abs_s_over_smax"]]} '
                f'cos={st_["defects"]["max_steered_cos"]:.1e}' for st_ in pr['steps']), flush=True)
            with open(a.out, 'w') as f:
                json.dump({'rows': rows, 'probes': probes}, f, indent=1)
    print(json.dumps({'cores': len(rows), 'realizable': [r['core'] for r in rows if r['realizable_tol1e-20']],
                      'max_rel_diff_vs_track': max(r['rel_diff_vs_track'] for r in rows),
                      'min_best': min(r['best_residual2'] for r in rows)}), flush=True)


if __name__ == '__main__':
    main()
