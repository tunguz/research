#!/usr/bin/env python3
"""Do the outside-region realizations of a core admit pairwise DISTINCT rays?

(1) Many box realizations (own LM, indep_real.py) -> least cross-setting ray distance
    1 - |<phi_u, phi_v>|^2 over 'determined' vertices (vertices on core edges, plus the third
    vertex of settings with exactly two edge vertices; in a setting with one edge vertex the
    other two can be rotated freely and are ignored).
(2) Forced separation: add one real equation |<phi_a, phi_b>|^2 = 1 - eta for the closest
    pair (a, b) and re-solve (box state).  A solution with all determined pairs separated
    is a distinct-ray realization outside the region.
Usage: python -B distinct.py STATE --core 261 --starts 120 --out results/distinct_261.json
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_real as R  # noqa: E402


def determined(core):
    used = set(zip(core.ux.tolist(), core.ui.tolist())) | set(zip(core.vx.tolist(), core.vi.tolist()))
    det = set(used)
    for x in range(core.P):
        on = [i for i in range(3) if (x, i) in used]
        if len(on) == 2:
            det.add((x, 3 - sum(on)))
    return det


def sep(core, U, det):
    best, pair = 1.0, None
    for x in range(core.P):
        for y in range(x + 1, core.P):
            O = np.abs(U[x].conj().T @ U[y]) ** 2
            for i in range(3):
                for j in range(3):
                    if (x, i) in det and (y, j) in det and 1 - O[i, j] < best:
                        best, pair = 1 - O[i, j], [(x, i), (y, j)]
    return best, pair


class SepCore:
    """edge residuals of a plain Core plus one real equation |<phi_a, phi_b>|^2 = 1 - eta."""

    def __init__(self, edges, pair, eta, w=1.0):
        self.base = R.Core(edges)
        self.P, self.n, self.E = self.base.P, self.base.n, self.base.E
        self.pa, self.pb, self.eta, self.w = tuple(pair[0]), tuple(pair[1]), eta, w

    def _q(self, U):
        (x, i), (y, j) = self.pa, self.pb
        a, b = U[x][:, i], U[y][:, j]
        c = np.vdot(a, b)
        return self.w * (abs(c) ** 2 - (1 - self.eta)), c, a, b

    def resid(self, U, g):
        out = self.base.resid(U, g)
        q = self._q(U)[0]
        return (np.concatenate([out[0], [q + 0j]]),) + out[1:]

    def resjac(self, U, g, dg):
        rr, J = self.base.resjac(U, g, dg)
        q, c, a, b = self._q(U)
        (x, i), (y, j) = self.pa, self.pb
        row = np.zeros(self.n)
        for k in range(9):
            da = -2.0 * (U[x] @ R.EB[k])[:, i]
            db = -2.0 * (U[y] @ R.EB[k])[:, j]
            row[9 * x + k] += self.w * 2 * np.real(np.conj(c) * np.vdot(da, b))
            row[9 * y + k] += self.w * 2 * np.real(np.conj(c) * np.vdot(a, db))
        return np.concatenate([rr, [q]]), np.vstack([J, row])


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--core', type=int, required=True)
    ap.add_argument('--starts', type=int, default=120)
    ap.add_argument('--etas', default='1e-3,1e-2,0.05,0.2')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    edges = [tuple(map(tuple, e)) for e in st['cores'][a.core]]
    core = R.Core(edges)
    det = determined(core)
    res = {'core': a.core, 'edges': edges, 'determined_vertices': sorted(det), 'free_sampling': []}
    pairs = {}
    for s in range(a.starts):
        rng = np.random.default_rng(3_300_000 + 1000 * a.core + s)
        cost, U, th, it = R.lm(core, R.haar(rng, core.P), rng.uniform(-np.pi, np.pi, 2), 'box')
        if cost < R.TOL_COST:
            g, _ = R.state(th, 'box')
            amp = R.amplitudes(g)
            d, p = sep(core, U, det)
            res['free_sampling'].append({'start': s, 'sep': d, 'pair': p, 'slack': float(amp[1] + amp[2] - 1)})
            pairs[str(p)] = pairs.get(str(p), 0) + 1
    fs = res['free_sampling']
    res['n_realized'] = len(fs)
    res['max_sep'] = max((f['sep'] for f in fs), default=None)
    res['closest_pair_counts'] = pairs
    print('core', a.core, 'realized', len(fs), 'of', a.starts, 'max sep %.3e' % (res['max_sep'] or -1), pairs, flush=True)
    # forced separation of the most frequent closest pair
    if fs:
        worst = sorted(fs, key=lambda f: f['sep'])[0]['pair']
        res['forced'] = []
        for eta in [float(x) for x in a.etas.split(',')]:
            sc = SepCore(edges, worst, eta)
            best = None
            for s in range(60):
                rng = np.random.default_rng(4_400_000 + 1000 * a.core + s)
                cost, U, th, it = R.lm(sc, R.haar(rng, core.P), rng.uniform(-np.pi, np.pi, 2), 'box')
                if best is None or cost < best[0]:
                    best = (cost, U, th)
                if cost < R.TOL_COST:
                    break
            cost, U, th = best
            g, _ = R.state(th, 'box')
            amp = R.amplitudes(g)
            d, p = sep(core, U, det)
            rec = {'eta': eta, 'pair': worst, 'cost': cost, 'realized': cost < R.TOL_COST, 'sep_all_determined': d,
                   'closest_pair_after': p, 'slack': float(amp[1] + amp[2] - 1), 'amp': amp.tolist(),
                   'edge_cost_only': float(np.sum(np.abs(core.resid(U, g)[0]) ** 2))}
            res['forced'].append(rec)
            print('  eta', eta, 'cost %.2e' % cost, 'sep %.3e' % d, p, 'slack %.3f' % rec['slack'], flush=True)
    json.dump(res, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
