#!/usr/bin/env python3
"""Tests of indep_encode.py's cover encoding against my own literal oracle of the model semantics,
and of my oracle against the track's semantic class cmodel.Config (comparison only).
Random (E, C, groups): C = all pairs inside a random class partition (<= 1 vertex per setting).
CNF built with rules=False and a vacuous bound; E, C, group selection fixed by assumptions.
"""
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_encode as IE  # noqa: E402

TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'


def oracle(P, E, C, groups):
    V = [(x, i) for x in range(P) for i in range(3)]
    Es = {frozenset(p) for p in E}
    parent = {v: v for v in V}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for a, b in C:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    cl = {v: find(v) for v in V}
    mem = {}
    for v in V:
        mem.setdefault(cl[v], []).append(v)

    def rec(u, v):
        for a in mem[cl[u]]:
            for b in mem[cl[v]]:
                if a[0] != b[0] and frozenset((a, b)) in Es:
                    return True
        return False

    def valid(g):
        if g[0] == 'T1':
            return True
        if g[0] == 'T2':
            return frozenset((g[1], g[2])) in Es
        T = g[1:]
        return all(rec(a, b) and cl[a] != cl[b] for a, b in itertools.combinations(T, 2))

    def outcomes(g):
        if g[0] == 'T1':
            u = g[1]
            return [lambda n: rec(u, n), lambda n: cl[n] == cl[u], lambda n: cl[n] == cl[u]]
        if g[0] == 'T2':
            u, v = g[1], g[2]
            return [lambda n: rec(u, n), lambda n: rec(v, n), lambda n: cl[n] in (cl[u], cl[v])]
        return [lambda n, a=a: rec(a, n) for a in g[1:]]

    if not all(valid(g) for g in groups):
        return False
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        if not any(all(any(o(n) for n in word) for o in outcomes(g)) for g in groups):
            return False
    return True


def rand_instance(P, rng, pe, pc, ng):
    V = [(x, i) for x in range(P) for i in range(3)]
    cross = [IE.kp(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    # class partition with <= 1 vertex per setting
    cls = []
    for v in rng.sample(V, len(V)):
        opts = [c for c in cls if all(w[0] != v[0] for w in c)]
        if opts and rng.random() < pc:
            rng.choice(opts).append(v)
        else:
            cls.append([v])
    C = [IE.kp(a, b) for c in cls for a, b in itertools.combinations(c, 2)]
    E = [p for p in cross if rng.random() < pe and p not in C]
    if rng.random() < 0.5:   # make E class-consistent (as a geometric configuration would be)
        cid = {v: k for k, c in enumerate(cls) for v in c}
        ce = {frozenset((cid[a], cid[b])) for a, b in E}
        E = [p for p in cross if frozenset((cid[p[0]], cid[p[1]])) in ce and cid[p[0]] != cid[p[1]]]
    allg = [('T1', u) for u in V] + [('T2',) + p for p in cross] + [('T3',) + T for T in itertools.combinations(V, 3)]
    groups = rng.sample(allg, ng)
    return E, C, groups, allg


def main():
    sys.path.insert(0, TRACK)
    import cmodel as M
    from pysat.solvers import Solver
    rng = random.Random(20261207)
    res = {}
    for P, ntr in ((3, 300), (4, 120)):
        en = IE.Enc(P, 10 ** 6, rules=False)
        s = Solver(name='cadical195', bootstrap_with=en.cls)
        gsel = {g[0]: g[1] for g in en.groups}
        st = {'trials': 0, 'agree_cnf': 0, 'disagree_cnf': 0, 'agree_track': 0, 'disagree_track': 0,
              'oracle_true': 0, 'with_C': 0, 'examples': []}
        tries = 0
        while st['trials'] < ntr and tries < 50 * ntr:
            tries += 1
            pe = rng.choice([0.3, 0.5, 0.7, 0.9])
            pc = rng.choice([0.0, 0.3, 0.6, 0.9])
            ng = rng.choice([3, 6, 10, 16, 25])
            E, C, groups, allg = rand_instance(P, rng, pe, pc, ng)
            # bias towards valid groups: drop invalid T2/T3 with prob .8
            o = oracle(P, E, C, groups)
            if not o and rng.random() < 0.6 and st['oracle_true'] < st['trials'] // 3:
                # try a greedy cover from valid groups to obtain positives
                groups2 = [g for g in rng.sample(allg, len(allg)) if _valid_only(P, E, C, g)][:60]
                o2 = oracle(P, E, C, groups2)
                if o2:
                    groups, o = groups2, o2
            st['trials'] += 1
            st['with_C'] += bool(C)
            st['oracle_true'] += o
            assum = [en.E(*p) if p in set(E) else -en.E(*p) for p in en.cross]
            assum += [en.C(*p) if p in set(C) else -en.C(*p) for p in en.cross]
            gs = set(groups)
            assum += [gsel[g[0]] if g[0] in gs else -gsel[g[0]] for g in en.groups]
            r = s.solve(assumptions=assum)
            if r == o:
                st['agree_cnf'] += 1
            else:
                st['disagree_cnf'] += 1
                if len(st['examples']) < 3:
                    st['examples'].append({'E': E, 'C': C, 'groups': groups, 'oracle': o, 'cnf': r})
            tg = [list(g[1:]) for g in groups]
            to = M.Config(P, E, C).covers(tg)
            if to == o:
                st['agree_track'] += 1
            else:
                st['disagree_track'] += 1
                if len(st['examples']) < 6:
                    st['examples'].append({'E': E, 'C': C, 'groups': groups, 'oracle': o, 'track': to})
        res[f'P{P}'] = st
        print(json.dumps({k: v for k, v in st.items() if k != 'examples'}), flush=True)
    json.dump(res, open(os.path.join(HERE, 'test_enc.json'), 'w'), indent=1, default=str)


def all_valid(P, E, C, g):
    return oracle(P, E, C, [g]) or _valid_only(P, E, C, g)


def _valid_only(P, E, C, g):
    # validity check alone, by the oracle's rule (cover of all words is not required)
    V = [(x, i) for x in range(P) for i in range(3)]
    if g[0] == 'T1':
        return True
    Es = {frozenset(p) for p in E}
    if g[0] == 'T2':
        return frozenset((g[1], g[2])) in Es
    parent = {v: v for v in V}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for a, b in C:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    cl = {v: find(v) for v in V}
    mem = {}
    for v in V:
        mem.setdefault(cl[v], []).append(v)

    def rec(u, v):
        return any(a[0] != b[0] and frozenset((a, b)) in Es for a in mem[cl[u]] for b in mem[cl[v]])
    return all(rec(a, b) and cl[a] != cl[b] for a, b in itertools.combinations(g[1:], 2))


if __name__ == '__main__':
    main()
