#!/usr/bin/env python3
"""Cross-check of the coverage semantics of coincident_model.py against a direct implementation.

Random instances on P settings: coincidence classes (pairs of rays from different settings), a
neighbourhood relation that respects the classes (coincident rays have identical cross-setting
neighbours; no edge inside a class), and a random selection of steered-basis Bob settings
(T1(v), T2(u,v) on an edge, T3 on a triangle).  Direct semantics: a basis excludes a word iff every
Bob vector is orthogonal to some ray of the word, where
  * the steered vector of v is orthogonal to the rays G-adjacent to v (cross-setting edges);
  * the two perpendicular vectors of T1(v) are orthogonal exactly to rays ~ v;
  * the perpendicular vector of T2(u,v) is orthogonal exactly to rays ~ u or ~ v.
CNF side: the model clauses of coincident_model.build (all except rule 2 / C4' / cardinality) with
edges, P(.,.,0) and group variables fixed by assumptions; SAT iff every word is excluded.
usage: coinc_crosscheck.py P N [seed]
"""
import itertools
import json
import random
import sys

import m1util as U


def main():
    P, N = int(sys.argv[1]), int(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed)
    from pysat.solvers import Solver
    import coincident_model as CM
    cnf, ids, V, cross = CM.build(P, 10 ** 6, None, True)
    id2 = {i: o for o, i in ids.obj2id.items()}
    keep = []
    for c in cnf.clauses:
        kinds = {id2[abs(l)][0] for l in c if abs(l) in id2}
        if kinds <= {'e', 'P'}:
            continue                    # rule 2 / C4': not part of the coverage semantics
        keep.append(c)
    s = Solver(name='cadical195', bootstrap_with=keep)
    g1 = {u: ids.id(('g1', u)) for u in V}
    g2 = {(u, v): ids.id(('g2', u, v)) for u, v in cross}
    g3 = {T: ids.id(('g3',) + T) for T in itertools.combinations(V, 3) if len({t[0] for t in T}) == 3}
    agree = 0
    stats = {'covered': 0, 'not_covered': 0, 'with_coincidence': 0}
    for trial in range(N):
        # coincidence classes
        cls = {v: {v} for v in V}
        for _ in range(rng.randint(0, 3)):
            u, v = rng.sample(V, 2)
            if u[0] == v[0] or len(cls[u]) > 1 or len(cls[v]) > 1:
                continue
            cls[u] = cls[v] = {u, v}
        reps = sorted({min(c) for c in cls.values()})
        rep = {v: min(cls[v]) for v in V}
        # edges between classes (respecting settings: no edge between rays of one setting)
        dens = rng.choice([0.25, 0.4, 0.55])
        E = set()
        for a, b in itertools.combinations(reps, 2):
            members = [(x, y) for x in cls[a] for y in cls[b]]
            if any(x[0] == y[0] for x, y in members):
                continue
            if rng.random() < dens:
                for x, y in members:
                    E.add((min(x, y), max(x, y)))
        adj = {v: set() for v in V}
        for x, y in E:
            adj[x].add(y)
            adj[y].add(x)
        coinc = {(min(u, v), max(u, v)) for u in V for v in cls[u] if u != v}
        # groups
        chosen = []
        for v in V:
            if rng.random() < 0.15:
                chosen.append(('T1', (v,)))
        for (u, v) in cross:
            if (u, v) in E and rng.random() < 0.15:
                chosen.append(('T2', (u, v)))
        for T in g3:
            if all((min(a, b), max(a, b)) in E for a, b in itertools.combinations(T, 2)) and rng.random() < 0.3:
                chosen.append(('T3', T))
        # direct semantics
        def excl(t, grp):
            kind, vs = grp
            word = [(x, t[x]) for x in range(P)]
            ws = set(word)
            nb = lambda v: bool(adj[v] & ws)
            inclass = lambda v: bool(cls[v] & ws)
            if kind == 'T1':
                v = vs[0]
                return nb(v) and inclass(v)
            if kind == 'T2':
                u, v = vs
                return nb(u) and nb(v) and (inclass(u) or inclass(v))
            return all(nb(q) for q in vs)
        covered = all(any(excl(t, g) for g in chosen) for t in itertools.product(range(3), repeat=P))
        # CNF side
        assume = []
        for (u, v) in cross:
            assume.append(ids.id(('e', u, v)) if (u, v) in E else -ids.id(('e', u, v)))
        for (u, v) in itertools.combinations(V, 2):
            key = ('P', u, v, 0)
            if key in ids.obj2id:
                assume.append(ids.obj2id[key] if (u, v) in coinc else -ids.obj2id[key])
        sel = {(k, vs) for k, vs in chosen}
        for v in V:
            assume.append(g1[v] if ('T1', (v,)) in sel else -g1[v])
        for k2 in g2:
            assume.append(g2[k2] if ('T2', k2) in sel else -g2[k2])
        for T in g3:
            assume.append(g3[T] if ('T3', T) in sel else -g3[T])
        sat = s.solve(assumptions=assume)
        agree += (sat == covered)
        stats['covered' if covered else 'not_covered'] += 1
        stats['with_coincidence'] += bool(coinc)
        if sat != covered:
            print('MISMATCH', trial, 'covered', covered, 'cnf', sat, 'coinc', sorted(coinc))
    out = {'P': P, 'trials': N, 'agree': agree, **stats}
    print(json.dumps(out))
    json.dump(out, open(f'{U.HERE}/coinc_crosscheck_P{P}.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
