#!/usr/bin/env python3
"""Check (track M2): with every coincidence variable set to 0, the coincident-ray CNF agrees with the
archived model nonmax/graph_sat.py build(P, B, tri_extra=True, symbreak=False).  For sampled
assignments of the edge and Bob-group variables (models of graph_sat with random phases, and the
same with one group removed), satisfiability with those variables fixed must agree in
  (a) graph_sat, (b) cmodel.build(coinc=False), (c) cmodel.build(coinc=True) + all c = 0.
usage: equiv_c0.py [--P 4] [--B 11] [--samples 200] [--seed 4]
"""
import argparse, json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax')))
import cmodel as M
import graph_sat as GS
from pysat.solvers import Solver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--samples', type=int, default=200)
    ap.add_argument('--seed', type=int, default=4)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    P, B = a.P, a.B
    rng = random.Random(a.seed)
    gcnf, gids, V, cross = GS.build(P, B, None, True, False)
    c0, p0, i0 = M.build(P, B, coinc=False)
    c1, p1, i1 = M.build(P, B, coinc=True)
    sg, s0, s1 = (Solver(name='cadical195', bootstrap_with=x) for x in (gcnf.clauses, c0, c1))
    zero_c = [-p1.id(('c',) + p) for p in i1['cross']]

    def gvars(ids, kind):
        out = {}
        for u in V:
            out[(u,)] = ids.id(('g1', u))
        for u, v in cross:
            out[(u, v)] = ids.id(('g2', u, v))
        for T in M.all_triples(P, False):
            out[T] = ids.id(('g3',) + T)
        return out
    Gg, G0, G1 = gvars(gids, 'g'), gvars(p0, '0'), gvars(p1, '1')
    agree = disagree = 0
    sat_count = 0
    edges_vars = [gids.id(('e', u, v)) for u, v in cross]
    while agree + disagree < a.samples:
        sg.set_phases([(v if rng.random() < 0.4 else -v) for v in edges_vars])
        if not sg.solve():
            break
        E, groups = GS.decode(sg.get_model(), gids, V, cross)
        Es = {M.vk(*p) for p in E}
        trials = [groups]
        if groups:
            trials.append([g for g in groups if g != rng.choice(groups)])
        for gr in trials:
            gset = {tuple(map(tuple, g)) for g in gr}
            def fix(ids, Gm):
                f = [ids.id(('e',) + M.vk(u, v)) * (1 if M.vk(u, v) in Es else -1) for u, v in cross]
                f += [var if k in gset else -var for k, var in Gm.items()]
                return f
            fixg = fix(gids, Gg)
            # graph_sat names g2 by its own (u, v) order and g3 by sorted triples, as cmodel does
            r = [sg.solve(assumptions=fixg), s0.solve(assumptions=fix(p0, G0)),
                 s1.solve(assumptions=fix(p1, G1) + zero_c + [-v for k, v in i1['g3'].items() if len({w[0] for w in k}) < 3])]
            if len(set(r)) == 1:
                agree += 1
                sat_count += r[0]
            else:
                disagree += 1
                if disagree <= 3:
                    print('DISAGREE', r, len(E), gr, flush=True)
        sg.add_clause([-gids.id(('e', u, v)) if M.vk(u, v) in Es else gids.id(('e', u, v)) for u, v in cross])
    res = {'P': P, 'B': B, 'samples': agree + disagree, 'agree': agree, 'disagree': disagree, 'sat_among_agree': sat_count}
    print(json.dumps(res))
    if a.out:
        json.dump(res, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
