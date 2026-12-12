#!/usr/bin/env python3
"""C8 stress test, part 3: a third, independently written implementation of the steered-basis model
(bitmasks; written from the physics, not from graph_sat.py or model_crosscheck.admissible), compared with
  (a) the CNF of nonmax/graph_sat.build(P, B, None, tri_extra=True, symbreak=False) under assumptions, and
  (b) model_crosscheck.admissible (track B2's re-implementation),
on samples drawn differently from the track's:
  * SAT models of the CNF under random assumptions (other RNG seed than the track's 7),
  * 1..3 stacked mutations of each model (the track used single mutations),
  * 'coverage-critical' mutations: delete one edge or group that some word needs uniquely,
  * fully random (graph, groups) pairs with random density and 0..B+2 random groups.

Semantics (Bob basis -> zero sets of its three outcomes; a word is excluded iff every outcome has
probability zero with some outcome of the word):
  T1(u)     = {s_u, q, q'} with q, q' spanning s_u-perp :  Z(s_u) = N(u),  Z(q) = Z(q') = {u}
  T2(u,v)   = {s_u, s_v, perp(u, v)}, u ~ v           :  Z(s_u) = N(u),  Z(s_v) = N(v),  Z(perp) = {u, v}
  T3(u,v,w) = {s_u, s_v, s_w}, a triangle on 3 settings: Z(s_q) = N(q)
Graph rules: R1 no 4-cycle on 4 distinct vertices (brute force over all 4-tuples), R2 no vertex with all 3
vertices of another setting as neighbours, R3 no two settings carrying all 6 edges off some permutation.
"""
import argparse
import itertools
import json
import os
import random
import time

import c8lib as L  # noqa: F401  (sets sys.path)


def popcount(x):
    return bin(x).count('1')


class Model3:
    def __init__(self, P, B):
        self.P, self.B = P, B
        self.nv = 3 * P
        self.setmask = [sum(1 << (3 * x + i) for i in range(3)) for x in range(P)]
        self.words = []
        for t in itertools.product(range(3), repeat=P):
            self.words.append(sum(1 << (3 * x + t[x]) for x in range(P)))

    def vid(self, u):
        return 3 * u[0] + u[1]

    def check(self, E, groups):
        nv = self.nv
        adj = [0] * nv
        for u, v in E:
            a, b = self.vid(u), self.vid(v)
            assert a // 3 != b // 3
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        # R1: a 4-cycle a-b-c-d-a on distinct vertices exists iff two distinct vertices a, c have
        # at least two common neighbours (b != d; a, c are not neighbours of themselves)
        for a, c in itertools.combinations(range(nv), 2):
            if popcount(adj[a] & adj[c]) >= 2:
                return False, 'R1'
        # R2
        for u in range(nv):
            for x in range(self.P):
                if x != u // 3 and (adj[u] & self.setmask[x]) == self.setmask[x]:
                    return False, 'R2'
        # R3
        for x, y in itertools.combinations(range(self.P), 2):
            for pi in itertools.permutations(range(3)):
                if all((adj[3 * x + i] >> (3 * y + j)) & 1 for i in range(3) for j in range(3) if j != pi[i]):
                    return False, 'R3'
        if len(groups) > self.B:
            return False, 'too many groups'
        zsets = []
        for g in groups:
            ids = [self.vid(u) for u in g]
            if len(ids) not in (1, 2, 3):
                return False, 'bad group'
            if len({i // 3 for i in ids}) != len(ids):
                return False, 'group settings'
            for i, j in itertools.combinations(ids, 2):
                if not (adj[i] >> j) & 1:
                    return False, 'group not a clique'
            if len(ids) == 1:
                u = ids[0]
                zsets.append([adj[u], 1 << u, 1 << u])
            elif len(ids) == 2:
                u, v = ids
                zsets.append([adj[u], adj[v], (1 << u) | (1 << v)])
            else:
                zsets.append([adj[q] for q in ids])
        for w in self.words:
            if not any(all(z & w for z in Z) for Z in zsets):
                return False, 'uncovered word'
        return True, 'ok'

    def needed(self, E, groups):
        """(edge or group) items such that removing it uncovers some word (coverage-critical)."""
        out = []
        for k in range(len(E)):
            ok, why = self.check(E[:k] + E[k + 1:], groups)
            if not ok and why == 'uncovered word':
                out.append(('e', k))
        for k in range(len(groups)):
            ok, why = self.check(E, groups[:k] + groups[k + 1:])
            if not ok and why == 'uncovered word':
                out.append(('g', k))
        return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--models', type=int, default=600)
    ap.add_argument('--random', type=int, default=3000)
    ap.add_argument('--seed', type=int, default=20261207)
    ap.add_argument('--out', default=os.path.join(L.HERE, 'crosscheck3.json'))
    a = ap.parse_args()
    from pysat.solvers import Solver
    import graph_sat as GS
    import model_crosscheck as MC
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
    gkeys = list(gvars)
    M3 = Model3(P, B)
    rng = random.Random(a.seed)

    def cnf_accepts(E, groups):
        Es = {frozenset(e) for e in E}
        G = {tuple(sorted(g)) for g in groups}
        for g in G:
            if g not in gvars:
                return None      # not representable in the CNF (e.g. T2 on one setting)
        ass = [(evar[k] if k in Es else -evar[k]) for k in evar]
        ass += [(gv if key in G else -gv) for key, gv in gvars.items()]
        return bool(s.solve(assumptions=ass))

    stats = {'pairs': 0, 'agree_all3': 0, 'disagree': 0, 'cnf_true': 0, 'cnf_false': 0, 'unrepresentable': 0,
             'reasons_model3': {}, 'by_source': {}}
    bad = []

    def compare(E, G, src):
        E = sorted({tuple(sorted(e)) for e in E})
        G = sorted({tuple(sorted(g)) for g in G})
        c = cnf_accepts(E, G)
        if c is None:
            stats['unrepresentable'] += 1
            return
        m2, _ = MC.admissible(P, B, E, [list(g) for g in G])
        m3, why = M3.check(E, G)
        stats['pairs'] += 1
        stats['cnf_true' if c else 'cnf_false'] += 1
        stats['reasons_model3'][why] = stats['reasons_model3'].get(why, 0) + 1
        bs = stats['by_source'].setdefault(src, {'pairs': 0, 'true': 0, 'disagree': 0})
        bs['pairs'] += 1
        bs['true'] += int(c)
        if c == m2 == m3:
            stats['agree_all3'] += 1
        else:
            stats['disagree'] += 1
            bs['disagree'] += 1
            bad.append({'src': src, 'edges': [list(map(list, e)) for e in E], 'groups': [list(map(list, g)) for g in G],
                        'cnf': c, 'b2_admissible': m2, 'model3': m3, 'why3': why})

    t0 = time.time()
    lits = list(evar.values())
    glits = list(gvars.values())
    nmod = 0
    while nmod < a.models:
        k1 = rng.randrange(0, 20)
        ass = [l if rng.random() < 0.5 else -l for l in rng.sample(lits, k1)]
        ass += [l if rng.random() < 0.3 else -l for l in rng.sample(glits, rng.randrange(0, 6))]
        if not s.solve(assumptions=ass):
            continue
        E, groups = GS.decode(s.get_model(), ids, Vv, cross)
        E = [tuple(sorted(e)) for e in E]
        groups = [tuple(sorted(g)) for g in groups]
        nmod += 1
        compare(E, groups, 'sat_model')
        # stacked random mutations
        for _ in range(3):
            E2, G2 = list(E), list(groups)
            for _m in range(rng.randrange(1, 4)):
                r = rng.random()
                if r < 0.25 and E2:
                    E2.remove(rng.choice(E2))
                elif r < 0.45:
                    u, v = rng.choice(cross)
                    if (u, v) not in E2:
                        E2.append((u, v))
                elif r < 0.6 and G2:
                    G2.remove(rng.choice(G2))
                elif r < 0.8:
                    G2.append(rng.choice(gkeys))
                elif G2:
                    G2[rng.randrange(len(G2))] = rng.choice(gkeys)
            compare(E2, G2, 'stacked_mutation')
        # coverage-critical deletions (and their repair by adding a random group)
        nd = M3.needed(E, groups)
        for kind, k in rng.sample(nd, min(3, len(nd))):
            if kind == 'e':
                E2 = E[:k] + E[k + 1:]
                G2 = [g for g in groups if all(frozenset(p) in {frozenset(x) for x in E2} for p in itertools.combinations(g, 2))]
                compare(E2, G2, 'critical_edge')
            else:
                G2 = groups[:k] + groups[k + 1:]
                compare(E, G2, 'critical_group')
                compare(E, G2 + [rng.choice(gkeys)], 'critical_group_plus_random')
    # fully random pairs
    for _ in range(a.random):
        dens = rng.choice([0.05, 0.1, 0.2, 0.3])
        E = [e for e in cross if rng.random() < dens]
        G = rng.sample(gkeys, rng.randrange(0, B + 3))
        compare(E, G, 'random')
    stats['seconds'] = round(time.time() - t0, 1)
    with open(a.out, 'w') as f:
        json.dump({'stats': stats, 'disagreements': bad[:50]}, f, indent=1)
    print(json.dumps(stats), flush=True)


if __name__ == '__main__':
    main()
