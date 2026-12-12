#!/usr/bin/env python3
"""C3 stress (numerical, negative-search): continue sampling the conditional 5xB formula (all 170 blocks,
all relabelled images enforced lazily) and test each fresh candidate with the loop's own numerical test
(real3, SMAX 7, 12 LM starts).  Unrealizable candidates are blocked whole (all images, lazily).
Looks for a realizable candidate the loop never reached; also measures whether the formula saturates.

usage: continue_loop.py --B 8 --time-limit 420 --out OUT.json
"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
M1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
sys.path.insert(0, M1)
import m1util as U  # noqa: E402
import numpy as np  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--time-limit', type=float, default=420)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    t0 = time.time()
    import final_check as FC
    import graph_sat as GS
    import cegar as CG
    import real3 as R3
    from pysat.solvers import Solver
    R3.SMAX = 7.0
    st = json.load(open(os.path.join(M1, 'state_5x8_final.json')))
    st['B'] = a.B
    P = st['P']
    prov = [k for k, pr in enumerate(st['provisional']) if pr.get('superseded_by_exact') is None]
    clauses, sections, ids = FC.build_formula(st, os.path.join(M1, 'certificates'), check=False, lex=True,
                                              provisional=prov)
    _, _, V, cross = GS.build(P, a.B, None, True, False)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    lazy = []
    for k, C in enumerate(st['cores']):
        Ce = U.edges_from_json(C)
        if U.nparts(Ce) > st['full_max']:
            lazy.append(U.LazyCore(Ce, ('exact', k)))
    for k in prov:
        Cb = U.edges_from_json(st['provisional'][k]['blocked'])
        if U.nparts(Cb) > st['full_max']:
            lazy.append(U.LazyCore(Cb, ('prov', k)))
    s = Solver(name='cadical195', bootstrap_with=clauses)
    cands, realizable, sat_calls, result = [], [], 0, None
    while time.time() - t0 < a.time_limit:
        sat_calls += 1
        if not s.solve():
            result = 'UNSAT (saturated: every candidate blocked)'
            break
        edges, groups = GS.decode(s.get_model(), ids, V, cross)
        full = U.canon_edges(edges)
        gadj, gdeg = U.graph_index(full)
        hit = 0
        for lz in lazy:
            for img, rl in lz.images(gadj, gdeg, cap=256):
                imgc = U.canon_edges([tuple(map(tuple, e)) for e in img])
                s.add_clause([-ev(u, v) for u, v in imgc])
                hit += 1
        if hit:
            continue
        S = U.canon_edges(CG.minimize(edges, groups, P))
        assert CG.covers(S, groups, P)
        ce, Pc, parts = CG.compress(S)
        best = np.inf
        for k in range(12):
            c, z = R3.one_start((Pc, ce, 50_000 + k, {}))
            best = min(best, c)
            if best < R3.TOL:
                break
        rec = {'n': len(cands), 'edges': len(S), 'groups': len(groups), 'best_res2': float(best),
               'realizable': bool(best < R3.TOL), 't': round(time.time() - t0, 1), 'S': U.edges_json(S),
               'group_list': groups}
        cands.append(rec)
        print(json.dumps({k: v for k, v in rec.items() if k not in ('S', 'group_list')}), flush=True)
        if best < R3.TOL:
            realizable.append(rec)
        s.add_clause([-ev(u, v) for u, v in S])
        lazy.append(U.LazyCore(S, ('cand', len(cands) - 1)))
        json.dump({'B': a.B, 'candidates': cands, 'realizable': realizable, 'sat_calls': sat_calls,
                   'result': result}, open(a.out, 'w'), indent=1)
    if result is None:
        result = 'time limit (not saturated)'
    out = {'B': a.B, 'result': result, 'fresh_candidates': len(cands), 'realizable': realizable,
           'sat_calls': sat_calls, 'seconds': round(time.time() - t0, 1),
           'min_best_res2': min((c['best_res2'] for c in cands), default=None), 'candidates': cands}
    json.dump(out, open(a.out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'candidates'}), flush=True)


if __name__ == '__main__':
    main()
