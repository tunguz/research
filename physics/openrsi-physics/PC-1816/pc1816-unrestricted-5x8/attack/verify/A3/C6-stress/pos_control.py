#!/usr/bin/env python3
"""C6 stress test: positive controls for the continuation of analyze_cont.py.

Graphs KNOWN to be realizable strictly inside the admissible region are realized first in
the real3 box at a state OUTSIDE the region (real3 starts, keep the first realization with
negative triangle slack); then analyze_cont.continuation must carry them inside.
Controls: (1) a single edge; (2) a 4-cycle-free path on 3 settings; (3)-(6) exact cores that
track A3's sanity_exact.json found realized inside the region (coincident rays allowed).

Usage: python -B pos_control.py --out pos_control.json
"""
import argparse
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(ROOT, 'nonmax'))
import numpy as np  # noqa: E402
import real3 as R3  # noqa: E402
from analyze_cont import continuation, Cont  # noqa: E402
from repro_outside import compress  # noqa: E402


def outside_realization(P, edges, seeds):
    for s in seeds:
        c, z = R3.one_start((P, edges, s, {}))
        if z is None or c >= R3.TOL:
            continue
        U, g, _ = R3.unpack(z, P)
        _, slack, ratio = Cont.state(g)
        if slack < -0.05:
            return z, s, float(slack)
    return None, None, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--n_exact', type=int, default=4)
    a = ap.parse_args()
    ctrls = [('single_edge', 2, [((0, 0), (1, 0))]),
             ('path3', 3, [((0, 0), (1, 0)), ((1, 1), (2, 0)), ((0, 1), (2, 1))])]
    sx = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/results/sanity_exact.json')))
    st = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')))
    for r in [r for r in sx['rows'] if r['realized']][:a.n_exact]:
        ce, Pc, _ = compress([tuple(map(tuple, e)) for e in st['cores'][r['core']]])
        ctrls.append((f"exact_core_{r['core']}", Pc, ce))
    out = []
    for name, P, edges in ctrls:
        z, s, sl = outside_realization(P, edges, range(500_000, 500_200))
        if z is None:
            out.append({'control': name, 'outside_realization_found': False})
            print(out[-1], flush=True)
            continue
        res = continuation((P, edges, z, 30, 0.02, 1e-3))
        row = {'control': name, 'P': P, 'n_edges': len(edges), 'outside_seed': s, 'slack0': sl,
               'reached_inside': res['inside'] is not None, 'best_realized': res['best_realized'],
               'steps': res['steps_done']}
        if res['inside']:
            row['inside_state'] = res['inside']['amplitudes']
            row['inside_slack'] = res['inside']['slack']
        out.append(row)
        print(json.dumps(row), flush=True)
    json.dump({'controls': out, 'all_reached_inside': all(r.get('reached_inside') for r in out)},
              open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
