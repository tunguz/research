#!/usr/bin/env python3
"""Replay the 5x8 steered-basis model against a FIXED list of cores (no numerics) and ask
which cores the verdict uses.

Every core k gets a selector literal s_k; its blocking clauses (all relabellings for cores
with <= LAZY_ABOVE images, lazily met relabellings otherwise, found by embedding exactly as
in cegar5x8.py) are guarded by -s_k.  The loop solves under the chosen selectors; a SAT
proposal is minimized and every met image of a lazy core is added.  If some proposal
contains no image of any selected core, the selected cores do NOT suffice (prints SAT).
Otherwise the solver ends UNSAT and get_core() returns a sufficient subset of selectors.

Usage:
  python -B replay_unsat.py results/state.json [--only exact|numerical|all] [--out results/replay_all.json]
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(2, os.path.join(ROOT, 'followup'))
sys.path.insert(3, os.path.join(ROOT, 'nonmax'))
import cegar as CG  # noqa: E402
import graph_sat as GS  # noqa: E402
import symbreak  # noqa: E402
from pysat.solvers import Solver  # noqa: E402
from cegar5x8 import nimages  # noqa: E402
from lazyembed import LazyCore, graph_index  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--preload', default=os.path.join(HERE, 'preload_cores.json'))
    ap.add_argument('--only', default='all', choices=['all', 'exact', 'numerical'])
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--lazy-above', type=int, default=40000)
    ap.add_argument('--minutes', type=float, default=20)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    P, B = a.P, a.B
    t0 = time.time()
    pre = json.load(open(a.preload))['cores']
    st = json.load(open(a.state))
    cores = [{'id': f'pre:{c["source"]}:{c["index"]}', 'edges': c['edges'], 'kind': c['kind']} for c in pre]
    for k, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
        cores.append({'id': f'new:{k}', 'edges': C, 'kind': inf['kind']})
    sel_cores = [c for c in cores if a.only == 'all' or c['kind'] == a.only]

    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((u, v))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(P, ev, ids):
        s.add_clause(c)
    lazy = []
    selmap = {}
    for k, c in enumerate(sel_cores):
        lit = ids.id(('sel', c['id']))
        selmap[lit] = c
        C = [tuple(map(tuple, e)) for e in c['edges']]
        if nimages(C, P) > a.lazy_above:
            lazy.append((lit, LazyCore(C)))
            s.add_clause([-lit] + [-ev(u, v) for u, v in C])
        else:
            for img in CG.images(C, P):
                s.add_clause([-lit] + [-ev(u, v) for u, v in img])
    assum = list(selmap)
    print(f'{len(sel_cores)} cores selected ({a.only}); lazy {len(lazy)}; setup {time.time()-t0:.1f}s', flush=True)
    rounds = 0
    verdict = None
    while time.time() - t0 < 60 * a.minutes:
        if not s.solve(assumptions=assum):
            used = [selmap[l] for l in s.get_core() if l in selmap]
            verdict = 'UNSAT'
            break
        rounds += 1
        edges, groups = GS.decode(s.get_model(), ids, V, cross)
        edges = [tuple(map(tuple, e)) for e in CG.minimize(edges, groups, P)]
        nh = 0
        gi = graph_index(edges)
        for idx, (lit, LCo) in enumerate(lazy):
            imgs = LCo.images(*gi, cap=24)
            for img in imgs:
                s.add_clause([-lit] + [-ev(u, v) for u, v in img])
                nh += 1
            if imgs:
                lazy.insert(0, lazy.pop(idx))
                break
        if nh == 0:
            verdict = 'SAT'
            break
    out = {'only': a.only, 'selected': len(sel_cores), 'rounds': rounds, 'verdict': verdict,
           'time_s': time.time() - t0}
    if verdict == 'UNSAT':
        out['sufficient_subset_size'] = len(used)
        out['sufficient_subset'] = [c['id'] for c in used]
        out['sufficient_subset_exact'] = sum(c['kind'] == 'exact' for c in used)
        out['sufficient_subset_numerical'] = sum(c['kind'] != 'exact' for c in used)
        print(f'UNSAT after {rounds} lazy rounds ({time.time()-t0:.0f}s); get_core uses {len(used)} cores: '
              f'{out["sufficient_subset_exact"]} exact, {out["sufficient_subset_numerical"]} numerical', flush=True)
    elif verdict == 'SAT':
        out['surviving_proposal'] = {'edges': edges, 'groups': groups}
        print(f'SAT: a proposal ({len(edges)} edges, {len(groups)} groups) contains no image of any selected core '
              f'({rounds} rounds, {time.time()-t0:.0f}s)', flush=True)
    else:
        print(f'undecided after {rounds} rounds ({time.time()-t0:.0f}s)', flush=True)
    if a.out:
        json.dump(out, open(a.out, 'w'), indent=1, default=list)


if __name__ == '__main__':
    main()
