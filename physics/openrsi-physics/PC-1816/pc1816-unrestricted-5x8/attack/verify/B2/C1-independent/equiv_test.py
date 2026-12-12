#!/usr/bin/env python3
"""Projection-equivalence test: my_cnf.build (no cores, no lex) vs the model definition
nonmax/graph_sat.build(P=4, B=11, E=None, tri_extra=True, symbreak=False).

For each test point (full assignment of the 54 edge variables and the 174 group variables) both
formulas are solved under assumptions fixing those variables; the verdicts must agree.  Test points:
the drop-one control solutions and many random perturbations of them (edge flips, group flips,
group additions beyond the bound), plus fresh solutions of my formula under random phases.
"""
import json
import os
import random
import sys

from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.abspath(os.path.join(HERE, '../../../../nonmax'))
sys.path.insert(0, NONMAX)
import graph_sat as GS  # model definition (read-only import)
import my_cnf as M


def main():
    out = sys.argv[1]
    n_pert = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    P, B = 4, 11
    cnfA, poolA, V, crossA = GS.build(P, B, None, True, False)
    clsB, poolB, info, crossB, groupsB = M.build(P, B, [], 'none')
    assert [tuple(map(tuple, c)) for c in crossA] == [tuple(map(tuple, c)) for c in crossB]
    cross = [tuple(map(tuple, c)) for c in crossA]
    # group identities
    gkeys = [('g1', m[0]) if k == 1 else (('g2',) + tuple(m) if k == 2 else ('g3',) + tuple(m))
             for _, m, k in groupsB]

    def litsA(edges, groups):
        es = set(edges)
        gs = set(groups)
        L = [poolA.id(('e', a, b)) * (1 if (a, b) in es else -1) for a, b in cross]
        for key in gkeys:
            L.append(poolA.id(key) * (1 if key in gs else -1))
        return L

    def litsB(edges, groups):
        es = set(edges)
        gs = set(groups)
        L = [poolB.id(('E', a, b)) * (1 if (a, b) in es else -1) for a, b in cross]
        for (g, m, k), key in zip(groupsB, gkeys):
            L.append(g * (1 if key in gs else -1))
        return L

    sA = Solver(name='cadical195', bootstrap_with=cnfA.clauses)
    sB = Solver(name='cadical195', bootstrap_with=clsB)
    rng = random.Random(7)

    def key_of(m):
        m = tuple(tuple(u) for u in m)
        return ('g1', m[0]) if len(m) == 1 else (('g2',) + m if len(m) == 2 else ('g3',) + m)

    seeds = []
    ctrl = json.load(open(os.path.join(HERE, 'runs/controls_drop1.json')))
    for row in ctrl:
        if 'solution' in row:
            ed = [tuple(sorted((tuple(a), tuple(b)))) for a, b in row['solution']['edges']]
            gr = [key_of(m) for m in row['solution']['groups']]
            seeds.append((ed, gr))
    # more seeds: solutions of my formula with random phases
    for r in range(20):
        s = Solver(name='cadical195', bootstrap_with=clsB)
        s.set_phases([poolB.id(('E', a, b)) * rng.choice([1, -1]) for a, b in cross] +
                     [g * rng.choice([1, -1]) for g, _, _ in groupsB])
        if s.solve():
            ed, gm = M.decode(s.get_model(), poolB, crossB, groupsB)
            seeds.append(([tuple(sorted(e)) for e in ed], [key_of(m) for m in gm]))
        s.delete()
    allg = gkeys
    tests = []
    for ed, gr in seeds:
        tests.append((ed, gr))
        for _ in range(n_pert // max(1, len(seeds)) + 1):
            e2, g2 = set(ed), set(gr)
            kind = rng.randrange(5)
            if kind == 0 and e2:
                e2.discard(rng.choice(sorted(e2)))
            elif kind == 1:
                e2 ^= {rng.choice(cross)}
            elif kind == 2 and g2:
                g2.discard(rng.choice(sorted(g2)))
            elif kind == 3:
                g2.add(rng.choice(allg))
            else:
                for _ in range(rng.randint(1, 4)):
                    e2 ^= {rng.choice(cross)}
                for _ in range(rng.randint(0, 2)):
                    g2 ^= {rng.choice(allg)}
            tests.append((sorted(e2), sorted(g2)))
    agree = 0
    disagree = []
    nsat = 0
    for ed, gr in tests:
        rA = sA.solve(assumptions=litsA(ed, gr))
        rB = sB.solve(assumptions=litsB(ed, gr))
        if rA == rB:
            agree += 1
            nsat += rA
        else:
            disagree.append({'edges': ed, 'groups': gr, 'graph_sat': rA, 'mine': rB})
    res = {'tests': len(tests), 'agree': agree, 'disagree': len(disagree), 'sat_points': nsat,
           'unsat_points': agree - nsat, 'examples': disagree[:5]}
    print({k: res[k] for k in res if k != 'examples'})
    json.dump(res, open(out, 'w'), indent=1, default=list)


if __name__ == '__main__':
    main()
