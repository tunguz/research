#!/usr/bin/env python3
"""Cross-check of the CNF encoding (nonmax/graph_sat.py) against an independent re-implementation
of the steered-basis model semantics (track B2).

For a G-adjacency graph E (cross-setting edges) and a list of Bob groups (T1 = [u], T2 = [u, v],
T3 = [u, v, w]) the model says: the configuration is admissible iff
  (R1) E has no 4-cycle (two distinct rays of C^3 have one common perpendicular),
  (R2) no vertex has 3 neighbours in one other setting,
  (R3) no two settings x, y and permutation pi with all six edges (x,i)-(y,j), j != pi(i),
  (G)  each T2 is an edge, each T3 a triangle on three settings, at most B groups,
  (C)  every Alice word w is excluded by some group, where a group (a Bob basis) excludes w iff
       every Bob outcome has probability zero with some outcome of w:
         T1(u):    outcomes s_u, q, q'   (q, q' span u-perp):  zero(s_u, a) iff a ~ u; zero(q, a) iff a = u
         T2(u,v):  outcomes s_u, s_v, p  (p = perp(u, v)):     zero(p, a) iff a in {u, v}
         T3(u,v,w): outcomes s_u, s_v, s_w.
This script samples many (E, groups) pairs: SAT models of the encoding (diversified with random
assumptions) and random single mutations of them (drop/add an edge, drop/add/replace a group).
For each pair it fixes every edge and group variable of the CNF by assumptions and compares
"CNF satisfiable" with the independent predicate.  Any disagreement is a bug in one of the two.

usage: model_crosscheck.py [--P 4] [--B 11] [--samples 400]
"""
import argparse
import itertools
import json
import os
import random
import time

import b2util as U


def admissible(P, B, E, groups):
    Es = {frozenset(e) for e in E}
    adj = {}
    for u, v in E:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    Vs = [(x, i) for x in range(P) for i in range(3)]
    # R1: no 4-cycle a-b-c-d-a on distinct vertices
    for a in Vs:
        for b, d in itertools.combinations(sorted(adj.get(a, ())), 2):
            common = (adj.get(b, set()) & adj.get(d, set())) - {a}
            if common:
                return False, 'R1'
    # R2
    for u in Vs:
        for x in range(P):
            if x != u[0] and all((x, i) in adj.get(u, ()) for i in range(3)):
                return False, 'R2'
    # R3
    for x, y in itertools.combinations(range(P), 2):
        for pi in itertools.permutations(range(3)):
            if all(frozenset(((x, i), (y, j))) in Es for i in range(3) for j in range(3) if j != pi[i]):
                return False, 'R3'
    # G
    if len(groups) > B:
        return False, 'too many groups'
    for g in groups:
        if len(g) >= 2:
            if len({w[0] for w in g}) != len(g):
                return False, 'group settings'
            for u, v in itertools.combinations(g, 2):
                if frozenset((u, v)) not in Es:
                    return False, 'group not a clique'
    # C
    def zero_sets(g):
        if len(g) == 1:
            u = g[0]
            return [adj.get(u, set()), {u}, {u}]
        if len(g) == 2:
            u, v = g
            return [adj.get(u, set()), adj.get(v, set()), {u, v}]
        return [adj.get(q, set()) for q in g]
    zs = [zero_sets(g) for g in groups]
    for t in itertools.product(range(3), repeat=P):
        word = {(x, t[x]) for x in range(P)}
        if not any(all(z & word for z in Z) for Z in zs):
            return False, 'uncovered word'
    return True, 'ok'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--samples', type=int, default=400)
    ap.add_argument('--out', default=os.path.join(U.HERE, 'model_crosscheck.json'))
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    P, B = a.P, a.B
    cnf, ids, Vv, cross = GS.build(P, B, None, True, False)
    s = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    evar = {frozenset((u, v)): ids.id(('e', min(u, v), max(u, v))) for u, v in cross}
    gvars = {}
    for u in Vv:
        gvars[(u,)] = ids.id(('g1', u))
    for u, v in cross:
        gvars[(u, v)] = ids.id(('g2', u, v))
    for T in itertools.combinations(Vv, 3):
        if len({t[0] for t in T}) == 3:
            gvars[T] = ids.id(('g3',) + T)
    rng = random.Random(7)

    def cnf_accepts(E, groups):
        Es = {frozenset(e) for e in E}
        G = {tuple(sorted(g)) for g in groups}
        ass = [(evar[k] if k in Es else -evar[k]) for k in evar]
        ass += [(gv if key in G else -gv) for key, gv in gvars.items()]
        return s.solve(assumptions=ass)

    def sample_model():
        lits = list(evar.values())
        ass = [l if rng.random() < 0.5 else -l for l in rng.sample(lits, rng.randrange(0, 12))]
        if not s.solve(assumptions=ass):
            return None
        return GS.decode(s.get_model(), ids, Vv, cross)

    stats = {'pairs': 0, 'agree': 0, 'disagree': 0, 'cnf_true': 0, 'cnf_false': 0, 'reasons': {}}
    bad = []
    t0 = time.time()
    while stats['pairs'] < a.samples:
        m = sample_model()
        if m is None:
            continue
        E, groups = m
        E = [tuple(sorted(e)) for e in E]
        groups = [tuple(sorted(g)) for g in groups]
        variants = [(E, groups)]
        for _ in range(4):
            E2, G2 = list(E), list(groups)
            r = rng.random()
            if r < 0.3 and E2:
                E2.remove(rng.choice(E2))
            elif r < 0.5:
                u, v = rng.choice(cross)
                if (u, v) not in E2:
                    E2.append((u, v))
            elif r < 0.7 and G2:
                G2.remove(rng.choice(G2))
            elif r < 0.85:
                G2.append(rng.choice(list(gvars)))
            elif G2:
                G2[rng.randrange(len(G2))] = rng.choice(list(gvars))
            G2 = sorted(set(G2))
            variants.append((E2, G2))
        for E2, G2 in variants:
            ok_sem, why = admissible(P, B, E2, [list(g) for g in G2])
            ok_cnf = cnf_accepts(E2, G2)
            stats['pairs'] += 1
            stats['cnf_true' if ok_cnf else 'cnf_false'] += 1
            stats['reasons'][why] = stats['reasons'].get(why, 0) + 1
            if bool(ok_cnf) == ok_sem:
                stats['agree'] += 1
            else:
                stats['disagree'] += 1
                bad.append({'edges': [list(map(list, e)) for e in E2], 'groups': [list(map(list, g)) for g in G2],
                            'cnf': bool(ok_cnf), 'semantic': ok_sem, 'why': why})
    stats['seconds'] = round(time.time() - t0, 1)
    # part 2: the graph rules alone.  The clauses of the encoding made only of negative edge literals
    # are exactly its graph rules; compare them with R1-R3 on random graphs, including graphs with
    # injected R2 patterns (a vertex joined to a whole setting) and R3 patterns (K33 minus a matching).
    inv = {v: k for k, v in evar.items()}
    rule_clauses = [c for c in cnf.clauses if all(l < 0 and -l in inv for l in c)]
    rs = {'graphs': 0, 'agree': 0, 'disagree': 0, 'violating': 0, 'injected_R2': 0, 'injected_R3': 0,
          'rule_clauses': len(rule_clauses)}
    Vs = [(x, i) for x in range(P) for i in range(3)]
    for t in range(3000):
        dens = rng.choice([0.05, 0.1, 0.15, 0.25])
        E = [e for e in cross if rng.random() < dens]
        kind = rng.random()
        if kind < 0.3:
            u = rng.choice(Vs)
            x = rng.choice([y for y in range(P) if y != u[0]])
            E += [tuple(sorted((u, (x, i)))) for i in range(3)]
            rs['injected_R2'] += 1
        elif kind < 0.6:
            x, y = sorted(rng.sample(range(P), 2))
            pi = rng.choice(list(itertools.permutations(range(3))))
            E += [((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]]
            rs['injected_R3'] += 1
        E = sorted(set(E))
        Es = {frozenset(e) for e in E}
        cnf_ok = all(any(inv[-l] not in Es for l in c) for c in rule_clauses)
        sem_ok, why = admissible(P, 10 ** 9, E, [[v] for v in Vs] + [[]] * 0)
        sem_rules = sem_ok or why not in ('R1', 'R2', 'R3')
        rs['graphs'] += 1
        rs['violating'] += not sem_rules
        if cnf_ok == sem_rules:
            rs['agree'] += 1
        else:
            rs['disagree'] += 1
            bad.append({'part': 2, 'edges': [list(map(list, e)) for e in E], 'cnf': cnf_ok, 'semantic': sem_rules})
    stats['graph_rules'] = rs
    with open(a.out, 'w') as f:
        json.dump({'stats': stats, 'disagreements': bad[:20]}, f, indent=1)
    print(json.dumps(stats), flush=True)


if __name__ == '__main__':
    main()
