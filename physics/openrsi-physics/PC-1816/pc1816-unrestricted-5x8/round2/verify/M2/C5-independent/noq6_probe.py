#!/usr/bin/env python3
"""Verifier C5 probe: is the Q6 restriction in the claim necessary?  Sample assignments that satisfy
the PROOF CNF's rule clauses (R1'..Q5, no Q6) but violate Q6 (crossed pattern c(u,v), c(w2,w),
e(u,w)=1, e(v,w2)=0 with u,w2 in x and v,w in y), and compare the CNF with my class-level semantics
exactly as indep_enc does.  Disagreements here are harmless for the UNSAT proofs (Q6 holds in every
geometric configuration: u ~ v and w ~ w2 give u^*w = 0 <=> v^*w2 = 0) but show that the encoding
is complete only modulo Q6.
usage: noq6_probe.py --P 4 --n 100 --seed 3 --out FILE
"""
import argparse
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_enc as IE  # noqa: E402
import cmodel as M  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--n', type=int, default=100)
    ap.add_argument('--seed', type=int, default=3)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    P = a.P
    rng = random.Random(a.seed)
    H = IE.Harness(P)
    rcl, rpool, rinfo = M.build(P, 1, coinc=True, card=False)
    rules = [c for c, t in zip(rcl, rinfo['tags']) if t in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')]
    rs = Solver(name='cadical195', bootstrap_with=rules)
    rev = {p: rpool.obj2id[('e',) + p] for p in H.cross}
    rcv = {p: rpool.obj2id[('c',) + p] for p in H.cross}
    stats = {k: 0 for k in ['configs_geo', 'configs_sat', 'geo_with_coincidence', 'sat_with_coincidence',
                            'geo_rule_violations', 'base_unsat', 'validity_checks', 'validity_mismatch',
                            'group_tests', 'words_excluded', 'complete_ok', 'complete_fail', 'sound_ok',
                            'sound_fail', 'multi_tests', 'multi_ok', 'multi_fail', 'same_setting_T3_groups',
                            'groups_on_merged_class']}
    stats['examples'] = []
    tries = 0
    while stats['configs_sat'] < a.n and tries < 50 * a.n:
        tries += 1
        x, y = rng.sample(range(P), 2)
        i, i2 = rng.sample(range(3), 2)
        j, j2 = rng.sample(range(3), 2)
        u, w2, v, w = (x, i), (x, i2), (y, j), (y, j2)
        ass = [rcv[M.vk(u, v)], rcv[M.vk(w2, w)], rev[M.vk(u, w)], -rev[M.vk(v, w2)]]
        rs.set_phases([(q if rng.random() < 0.3 else -q) for q in rev.values()] +
                      [(q if rng.random() < 0.15 else -q) for q in rcv.values()])
        if not rs.solve(assumptions=ass):
            continue
        m = set(l for l in rs.get_model() if l > 0)
        E = [p for p in H.cross if rev[p] in m]
        C = [p for p in H.cross if rcv[p] in m]
        stats['configs_sat'] += 1
        sem = IE.Sem(P, E, C)
        IE.test_config(H, sem, E, C, rng, 2, stats, 'noq6')
    stats['tries'] = tries
    print(json.dumps({k: v for k, v in stats.items() if k != 'examples'}))
    if stats['examples']:
        ex = stats['examples'][0]
        print('EXAMPLE', json.dumps({k: ex[k] for k in ex if k in ('kind', 'g', 'cnf', 'sem', 'words')}, default=str))
    if a.out:
        json.dump({k: v for k, v in stats.items() if k != 'examples'} | {'first_examples': stats['examples'][:3]},
                  open(a.out, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
