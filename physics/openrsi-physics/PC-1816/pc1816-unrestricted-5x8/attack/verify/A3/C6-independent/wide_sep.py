#!/usr/bin/env python3
"""Forced ray separation in WIDER state boxes (|log g| <= C) for cores whose box realizations
all have a coincident ray pair.  Free sampling and forced separation (distinct.SepCore).
Usage: python -B wide_sep.py STATE --core 261 --C 8,12,20 --out results/wide_261.json
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_real as R  # noqa: E402
import distinct as D  # noqa: E402

_orig = R.state


def state(theta, mode):
    if isinstance(mode, tuple) and mode[0] == 'wide':
        C = mode[1]
        c, dc = C * np.sin(theta), C * np.cos(theta)
        g = np.array([1.0, np.exp(c[0]), np.exp(c[1])])
        dg = np.zeros((2, 3)); dg[0, 1] = g[1] * dc[0]; dg[1, 2] = g[2] * dc[1]
        return g, dg
    return _orig(theta, mode)


R.state = state


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--core', type=int, required=True)
    ap.add_argument('--C', default='8,12,20')
    ap.add_argument('--starts', type=int, default=80)
    ap.add_argument('--etas', default='0.01,0.1')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    edges = [tuple(map(tuple, e)) for e in st['cores'][a.core]]
    core = R.Core(edges)
    det = D.determined(core)
    out = {'core': a.core, 'runs': []}
    for C in [float(x) for x in a.C.split(',')]:
        mode = ('wide', C)
        seps, pairs, nreal, slacks, logg = [], {}, 0, [], []
        for s in range(a.starts):
            rng = np.random.default_rng(6_600_000 + 1000 * a.core + s)
            cost, U, th, it = R.lm(core, R.haar(rng, core.P), rng.uniform(-np.pi, np.pi, 2), mode)
            if cost < R.TOL_COST:
                nreal += 1
                d, p = D.sep(core, U, det)
                seps.append(d); pairs[str(p)] = pairs.get(str(p), 0) + 1
                g, _ = R.state(th, mode); amp = R.amplitudes(g)
                slacks.append(float(amp[1] + amp[2] - 1)); logg.append(float(np.log(g.max() / g.min())))
        rec = {'C': C, 'free_realized': nreal, 'free_max_sep': max(seps) if seps else None, 'free_pairs': pairs,
               'free_max_slack': max(slacks) if slacks else None, 'free_logg_range': [min(logg), max(logg)] if logg else None,
               'forced': []}
        print('core', a.core, 'C', C, 'free realized', nreal, 'max sep', rec['free_max_sep'], pairs, flush=True)
        if seps:
            worst = eval(sorted(pairs, key=lambda k: -pairs[k])[0])
            for eta in [float(x) for x in a.etas.split(',')]:
                sc = D.SepCore(edges, worst, eta)
                best = None
                for s in range(a.starts):
                    rng = np.random.default_rng(8_800_000 + 1000 * a.core + s)
                    cost, U, th, it = R.lm(sc, R.haar(rng, core.P), rng.uniform(-np.pi, np.pi, 2), mode, maxit=3000)
                    if best is None or cost < best[0]:
                        best = (cost, U, th)
                    if cost < R.TOL_COST:
                        break
                cost, U, th = best
                g, _ = R.state(th, mode); amp = R.amplitudes(g)
                d, p = D.sep(core, U, det)
                f = {'eta': eta, 'pair': worst, 'best_cost': cost, 'realized': cost < R.TOL_COST, 'sep_after': d,
                     'closest_after': p, 'slack': float(amp[1] + amp[2] - 1), 'log_g_range': float(np.log(g.max() / g.min()))}
                rec['forced'].append(f)
                print('   forced eta', eta, 'best cost %.2e' % cost, 'sep_after %.2e' % d, p,
                      'log g range %.2f' % f['log_g_range'], flush=True)
        out['runs'].append(rec)
        json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
