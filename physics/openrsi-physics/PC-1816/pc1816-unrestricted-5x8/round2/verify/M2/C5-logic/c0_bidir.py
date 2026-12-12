#!/usr/bin/env python3
"""Adversarial re-test of the all-c=0 agreement (claim C5): bidirectional sampling.
equiv_c0.py only samples models of graph_sat (plus one-group-removed variants).  Here samples come
from (a) models of cmodel.build(coinc=True) with every c = 0, (b) random rule-consistent edge sets
with random (valid or invalid) group sets, and (c) single perturbations (edge flip, group added,
group removed) of both; satisfiability with e and all group variables fixed must agree between
graph_sat.build(P, B, None, True, False), cmodel.build(coinc=False) and cmodel.build(coinc=True)+c=0.
"""
import argparse
import itertools
import json
import os
import random
import sys

COINC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
NONMAX = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax'
sys.path.insert(0, COINC)
sys.path.insert(0, NONMAX)
import cmodel as M  # noqa: E402
import graph_sat as GS  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--samples', type=int, default=600)
    ap.add_argument('--seed', type=int, default=77)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    P, B = a.P, a.B
    rng = random.Random(a.seed)
    gcnf, gids, V, cross = GS.build(P, B, None, True, False)
    c0, p0, i0 = M.build(P, B, coinc=False)
    c1, p1, i1 = M.build(P, B, coinc=True)
    sg, s0, s1 = (Solver(name='cadical195', bootstrap_with=x) for x in (gcnf.clauses, c0, c1))
    gen = Solver(name='cadical195', bootstrap_with=c1)       # generator of cmodel(c=0) models
    zero_c = [-p1.id(('c',) + p) for p in i1['cross']]
    # rule-only solver (c = 0) for random edge sets
    rc, rp, ri = M.build(P, 1, coinc=False, card=False)
    rules = [c for c, t in zip(rc, ri['tags']) if t in ('R1', 'R2', 'R3')]
    rs = Solver(name='cadical195', bootstrap_with=rules)
    keys = [(u,) for u in V] + [tuple(p) for p in cross] + list(M.all_triples(P, False))

    def gv(ids, k):
        if len(k) == 1:
            return ids.id(('g1', k[0]))
        if len(k) == 2:
            return ids.id(('g2', k[0], k[1]))
        return ids.id(('g3',) + tuple(k))

    same3 = [v for k, v in i1['g3'].items() if len({w[0] for w in k}) < 3]

    def verdicts(Es, gset):
        out = []
        for slv, ids, extra in ((sg, gids, []), (s0, p0, []), (s1, p1, zero_c + [-v for v in same3])):
            top0 = ids.top
            f = [ids.id(('e',) + p) * (1 if p in Es else -1) for p in cross]
            f += [gv(ids, k) if k in gset else -gv(ids, k) for k in keys]
            assert ids.top == top0, 'assumption names created fresh variables'
            out.append(slv.solve(assumptions=f + extra))
        return out

    st = {'P': P, 'B': B, 'seed': a.seed, 'tests': 0, 'agree': 0, 'disagree': 0, 'sat': 0, 'unsat': 0,
          'by_source': {}, 'examples': []}

    def record(src, Es, gset):
        r = verdicts(Es, gset)
        st['tests'] += 1
        d = st['by_source'].setdefault(src, {'tests': 0, 'sat': 0, 'disagree': 0})
        d['tests'] += 1
        if len(set(r)) == 1:
            st['agree'] += 1
            st['sat' if r[0] else 'unsat'] += 1
            d['sat'] += r[0]
        else:
            st['disagree'] += 1
            d['disagree'] += 1
            if len(st['examples']) < 5:
                st['examples'].append({'src': src, 'r': r, 'E': sorted(Es), 'groups': sorted(gset)})
        return r

    def perturb(src, Es, gset):
        # edge flip
        p = rng.choice(cross)
        E2 = set(Es) ^ {p}
        record(src + '+flip', E2, gset)
        # group added
        k = rng.choice(keys)
        record(src + '+add', Es, set(gset) | {k})
        if gset:
            k = rng.choice(sorted(gset))
            record(src + '+del', Es, set(gset) - {k})

    n = 0
    while n < a.samples:
        n += 1
        if n % 2 == 0:
            gen.set_phases([(v if rng.random() < 0.4 else -v) for v in (p1.id(('e',) + q) for q in cross)])
            if not gen.solve(assumptions=zero_c):
                break
            ms = set(l for l in gen.get_model() if l > 0)
            Es = {q for q in cross if p1.id(('e',) + q) in ms}
            gset = {k for k in keys if gv(p1, k) in ms}
            r = record('cmodel_c0_model', Es, gset)
            perturb('cmodel_c0_model', Es, gset)
            gen.add_clause([-p1.id(('e',) + q) if q in Es else p1.id(('e',) + q) for q in cross])
        else:
            rs.set_phases([(v if rng.random() < rng.uniform(0.2, 0.6) else -v) for v in (rp.id(('e',) + q) for q in cross)])
            if not rs.solve():
                break
            ms = set(l for l in rs.get_model() if l > 0)
            Es = {q for q in cross if rp.id(('e',) + q) in ms}
            cfg = M.Config(P, sorted(Es), [])
            valid = [k for k in keys if cfg.group_valid(list(k))]
            gset = set(rng.sample(valid, min(len(valid), rng.randint(1, B))))
            record('random_valid_groups', Es, gset)
            perturb('random_valid_groups', Es, gset)
    json.dump(st, open(a.out, 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in st.items() if k != 'examples'}))


if __name__ == '__main__':
    main()
