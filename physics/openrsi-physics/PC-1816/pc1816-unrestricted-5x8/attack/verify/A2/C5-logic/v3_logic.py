#!/usr/bin/env python3
"""C5 audit, part 3 (single process): decision logic of region_real.test, helpers, seeds.

(1) per-start interior success with the default seeds 0..11 and 0..31 (both modes);
(2) a legal execution order of imap_unordered in which test() breaks on an interior realization
    but then decides ok from a lower-cost point on the excluded triangle edge (the verdict is then
    left to interior_retry); a sequential fake pool makes the order deterministic;
(3) unpack / switch_mode round trips; open-mode triangle slack in double precision.
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import region_real as RR  # noqa: E402
from test_real2 import CASES  # noqa: E402

OUT = {}


class OrderedPool:
    """Stand-in for multiprocessing.Pool: runs jobs sequentially, yields them in a chosen order."""

    def __init__(self, order_key=None):
        self.order_key = order_key

    def imap_unordered(self, f, jobs, chunksize=1):
        res = [f(j) for j in jobs]
        if self.order_key is not None:
            res.sort(key=self.order_key)
        for r in res:
            yield r


def per_start(seeds):
    rows = []
    for name, E, P in CASES[1:]:
        for mode in ('closed', 'open'):
            n_ok, n_edge = 0, 0
            for s in seeds:
                c, z, nf, sd = RR.one_start((P, E, 13, mode, s, 1500, {}))
                inf = RR.Problem(P, E, 13, mode).state_info(z)
                if c < RR.TOL and RR.interior(inf):
                    n_ok += 1
                elif c < RR.TOL:
                    n_edge += 1
            rows.append(dict(name=name, mode=mode, seeds=f'{seeds[0]}..{seeds[-1]}', interior=n_ok, edge_subtol=n_edge,
                             n=len(seeds)))
            print(f'[per-start seeds {seeds[0]}..{seeds[-1]}] {name} [{mode}]: interior {n_ok}/{len(seeds)}, '
                  f'sub-tol on triangle edge {n_edge}', flush=True)
    return rows


def decision_demo():
    out = []
    calls = []
    orig = RR.interior_retry

    def spy(*a, **k):
        r = orig(*a, **k)
        calls.append(None if r is None else float(r[0]))
        return r

    RR.interior_retry = spy
    try:
        for (name, E, P), seed0 in ((CASES[2], 1000), (CASES[3], 1000)):
            # gather the 12 start results of v2 (same seeds), find an edge sub-tol point
            res = {}
            for s in range(seed0, seed0 + 12):
                c, z, nf, sd = RR.one_start((P, E, 13, 'closed', s, 1500, {}))
                inf = RR.Problem(P, E, 13, 'closed').state_info(z)
                res[s] = (c, bool(c < RR.TOL and RR.interior(inf)), inf['triangle_slack'])
            edge = [s for s, r in res.items() if r[0] < RR.TOL and not r[1]]
            inter = [s for s, r in res.items() if r[1]]
            if not edge:
                print(f'[demo] {name}: no edge point among seeds; skipped')
                continue
            se = edge[0]
            si = max(inter, key=lambda s: res[s][0])       # interior realization with the largest cost
            if not res[si][0] > res[se][0]:
                print(f'[demo] {name}: edge point (cost {res[se][0]:.1e}) is not below every interior cost; skipped')
                out.append(dict(name=name, skipped='edge cost not below interior costs', edge_seed=se,
                                edge_cost=res[se][0], max_interior_cost=res[si][0]))
                continue
            order = {se: 0, si: 1}
            pool = OrderedPool(order_key=lambda r: order.get(r[3], 2 + r[3]))
            calls.clear()
            ok, c, z = RR.test(E, P, pool, starts=12, m=13, seed0=seed0, mode='closed', polish=0)
            inf = RR.Problem(P, E, 13, 'closed').state_info(z)
            row = dict(name=name, edge_seed=se, edge_cost=res[se][0], edge_slack=res[se][2],
                       interior_seed=si, interior_cost=res[si][0], ok=ok, returned_cost=c,
                       returned_slack=inf['triangle_slack'], interior_retry_calls=list(calls))
            out.append(row)
            print(f'[demo] {name}: yielded edge seed {se} (cost {res[se][0]:.1e}, slack {res[se][2]:.1e}) then interior '
                  f'seed {si} (cost {res[si][0]:.1e}) -> loop breaks; test() decided from the edge point and called '
                  f'interior_retry {len(calls)}x (result {calls}); final ok={ok}', flush=True)
            # same order, but interior_retry disabled: what would test() return without the rescue?
            RR.interior_retry = lambda *a, **k: None
            ok2, c2, z2 = RR.test(E, P, pool, starts=12, m=13, seed0=seed0, mode='closed', polish=0)
            RR.interior_retry = spy
            row['ok_if_retry_fails'] = ok2
            print(f'[demo] {name}: if interior_retry fails, test() returns ok={ok2} although seed {si} is an '
                  f'interior realization (cost {res[si][0]:.1e})', flush=True)
    finally:
        RR.interior_retry = orig
    return out


def helpers():
    out = {}
    rng = np.random.default_rng(3)
    E, P = CASES[0][1], CASES[0][2]
    worst = 0.0
    for _ in range(200):
        pb = RR.Problem(P, E, 13, 'closed')
        z = pb.start(rng)
        z[6 * pb.nvec + 1] = rng.uniform(0.05, np.pi - 0.05)      # v not too small
        zo = RR.switch_mode(z, pb.nvec, 13, 'closed', 'open')
        zc = RR.switch_mode(zo, pb.nvec, 13, 'open', 'closed')
        g1, _ = RR.Region(13, 'closed').state(z[6 * pb.nvec:])
        g2, _ = RR.Region(13, 'open').state(zo[6 * pb.nvec:])
        g3, _ = RR.Region(13, 'closed').state(zc[6 * pb.nvec:])
        worst = max(worst, float(np.max(np.abs(g1 - g2))), float(np.max(np.abs(g1 - g3))))
        U, g, L = RR.unpack(z, P, 13, 'closed')
        V, gg, _ = pb.split(z)
        assert np.allclose(g, gg) and np.allclose(U[1][:, 2], V[5])
    out['switch_mode_worst_g_diff'] = worst
    # open mode in double precision: triangle slack as b grows
    Ro = RR.Region(13, 'open')
    sl = []
    for b in np.linspace(4, 8, 17):
        u, v, _, _ = Ro.uv(np.array([np.pi / 2 * 0.3, b]))
        s, _, _ = Ro.amplitudes(u, v)
        sl.append((float(b), float(v), float(s[0] + s[1] - 1)))
    first_zero = next((b for b, v, x in sl if x <= 0), None)
    out['open_slack'] = sl
    out['open_first_b_with_zero_slack'] = first_zero
    print(f'[helpers] switch_mode round trip worst |g diff| = {worst:.1e}; open mode: triangle slack evaluates to '
          f'<= 0 in double precision from b = {first_zero} on')
    return out


if __name__ == '__main__':
    OUT['per_start_0_11'] = per_start(list(range(12)))
    OUT['decision_demo'] = decision_demo()
    OUT['helpers'] = helpers()
    OUT['per_start_0_31'] = per_start(list(range(32)))
    json.dump(OUT, open(os.path.join(HERE, 'v3_results.json'), 'w'), indent=1, default=float)
