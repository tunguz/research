#!/usr/bin/env python3
"""Verifier C5: compare my semantics (indep_enc.Sem) with the track's cmodel.Config on group
validity and on every (group, word) exclusion, for configurations from the three sources of
indep_enc (exact geometric, rules+Q6 SAT samples, forced T3 + disjoint word).  Since indep_enc
shows CNF == my semantics, agreement here gives CNF == cmodel.Config as the claim states.
usage: sem_vs_config.py --P 4 --n 300 --seed 5 --out FILE
"""
import argparse
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_enc as IE  # noqa: E402
import cmodel as M  # noqa: E402  (imported by indep_enc from the track folder)
from pysat.solvers import Solver  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--n', type=int, default=300)
    ap.add_argument('--seed', type=int, default=5)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    P = a.P
    rng = random.Random(a.seed)
    H = IE.Harness(P)
    rcl, rpool, rinfo = M.build(P, 1, coinc=True, card=False, q6=True)
    rules = [c for c, t in zip(rcl, rinfo['tags']) if t in ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5', 'Q6')]
    rs = Solver(name='cadical195', bootstrap_with=rules)
    rev = {p: rpool.obj2id[('e',) + p] for p in H.cross}
    rcv = {p: rpool.obj2id[('c',) + p] for p in H.cross}
    st = {'configs': 0, 'by_src': {}, 'group_checks': 0, 'valid_disagree': 0, 'excl_checks': 0, 'excl_disagree': 0}
    words = [tuple(t) for t in itertools.product(range(3), repeat=P)]
    while st['configs'] < a.n:
        src = rng.choice(['geo', 'sat', 'tri'])
        if src == 'geo':
            E, C, _ = IE.gen_geo(P, rng)
        elif src == 'sat':
            r = IE.gen_sat(H, rs, rev, rcv, rng)
            if r is None:
                continue
            E, C = r
        else:
            r = IE.gen_tri(H, rs, rev, rcv, rng)
            if r is None:
                continue
            E, C = r
        st['configs'] += 1
        st['by_src'][src] = st['by_src'].get(src, 0) + 1
        mine = IE.Sem(P, E, C)
        cfg = M.Config(P, E, C)
        for g in H.gv:
            st['group_checks'] += 1
            v1, v2 = mine.valid(g), cfg.group_valid(list(g))
            if v1 != v2:
                st['valid_disagree'] += 1
                continue
            if not v1:
                continue
            for t in words:
                w = [(x, t[x]) for x in range(P)]
                st['excl_checks'] += 1
                if mine.excluded(w, g) != cfg.excluded(w, list(g)):
                    st['excl_disagree'] += 1
    print(json.dumps(st))
    if a.out:
        json.dump(st, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
