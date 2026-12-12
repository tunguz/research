#!/usr/bin/env python3
"""Verifier C4-logic: independent re-encoding of the coincident-ray steered-basis model at P = 3.

Written from the model definition (results.json 'model'), NOT from cmodel.py.  No lex-leader
clauses and no cardinality constraint (any number of Bob settings).  Coverage uses the CLASS-LEVEL
semantics with the most permissive reading:
  R(u,v)  recorded orthogonality of class(u), class(v): some a in class(u), b in class(v) in different
          settings with e(a,b)  (one-directional: R -> OR of witnesses, so the solver may use it
          whenever a witness exists).
  T1(u)   any u: excludes W iff some n0 in W lies in class(u) and some n in W has R(u,n).
  T2(u,v) e(u,v): outcomes u^, v^ need R(.,n) with n in W; perp needs n in W in class(u) or class(v).
  T3(T)   any 3 distinct vertices with pairwise R: each q in T needs R(q,n), n in W, n != q.
Rules: R1', R2, R3', Q1-Q5 (each can be switched off for ablation).
Core: the 5-edge core of runs/P3B200.json, blocked under all 6 * 6^3 relabellings.
"""
import argparse
import itertools
import json
import os
import time

from pysat.formula import IDPool
from pysat.solvers import Solver

P = 3
V = [(x, i) for x in range(P) for i in range(3)]
CORE = [((0, 0), (2, 2)), ((0, 1), (2, 2)), ((0, 2), (1, 0)), ((0, 2), (1, 2)), ((1, 1), (2, 2))]
ALL_RULES = ('R1', 'R2', 'R3', 'Q1', 'Q2', 'Q3', 'Q4', 'Q5')


def k2(u, v):
    return (u, v) if u < v else (v, u)


def core_images(core):
    out = set()
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            f = lambda w: (sig[w[0]], pis[w[0]][w[1]])
            out.add(frozenset(k2(f(a), f(b)) for a, b in core))
    return out


def build(rules=ALL_RULES, with_core=True, use_t2=True, use_t1_coinc=True, selectors=False):
    pool = IDPool()
    cls = []
    E = lambda u, v: pool.id(('E',) + k2(u, v))
    C = lambda u, v: pool.id(('C',) + k2(u, v))
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    for u, v in cross:
        E(u, v)
    for u, v in cross:
        C(u, v)
    if 'R2' in rules:
        for u in V:
            for y in range(P):
                if y != u[0]:
                    cls.append([-E(u, (y, j)) for j in range(3)])
    if 'R1' in rules:
        for p, q, r, s in itertools.permutations(V, 4):
            cyc = [(p, q), (q, r), (r, s), (s, p)]
            if any(a[0] == b[0] for a, b in cyc):
                continue
            cl = [-E(a, b) for a, b in cyc]
            if p[0] != r[0]:
                cl.append(C(p, r))
            if q[0] != s[0]:
                cl.append(C(q, s))
            cls.append(cl)
    if 'R3' in rules:
        for x, y in itertools.permutations(range(P), 2):
            for pi in itertools.permutations(range(3)):
                hexa = [-E((x, i), (y, j)) for i in range(3) for j in range(3) if j != pi[i]]
                for i in range(3):
                    cls.append(hexa + [C((x, i), (y, pi[i]))])
    if 'Q1' in rules:
        for u, v in cross:
            cls.append([-C(u, v), -E(u, v)])
    if 'Q2' in rules:
        for u in V:
            for y in range(P):
                if y == u[0]:
                    continue
                for j, k in itertools.combinations(range(3), 2):
                    cls.append([-C(u, (y, j)), -C(u, (y, k))])
    if 'Q3' in rules:
        for u, v, w in itertools.permutations(V, 3):
            if len({u[0], v[0], w[0]}) == 3:
                cls.append([-C(u, v), -C(v, w), C(u, w)])
    if 'Q4' in rules:
        for u, v in cross:
            for w in V:
                if w[0] in (u[0], v[0]):
                    continue
                cls.append([-C(u, v), -E(u, w), E(v, w)])
                cls.append([-C(u, v), E(u, w), -E(v, w)])
    if 'Q5' in rules:
        for x, y in itertools.permutations(range(P), 2):
            for i, i2 in itertools.permutations(range(3), 2):
                for j, j2 in itertools.permutations(range(3), 2):
                    cls.append([-C((x, i), (y, j)), -C((x, i2), (y, j2)), C((x, 3 - i - i2), (y, 3 - j - j2))])

    # class membership literal: "a in class(u)"  (True / None-impossible / literal)
    def mem(u, a):
        if a == u:
            return True
        if a[0] == u[0]:
            return None
        return C(u, a)

    Rcache = {}

    def R(u, v):
        key = k2(u, v)
        if key in Rcache:
            return Rcache[key]
        r = pool.id(('R',) + key)
        wits = []
        for a in V:
            ma = mem(key[0], a)
            if ma is None:
                continue
            for b in V:
                if b[0] == a[0]:
                    continue
                mb = mem(key[1], b)
                if mb is None:
                    continue
                w = pool.id(('Rw', key, a, b))
                wits.append(w)
                cls.append([-w, E(a, b)])
                if ma is not True:
                    cls.append([-w, ma])
                if mb is not True:
                    cls.append([-w, mb])
        cls.append([-r] + wits)
        Rcache[key] = r
        return r

    triples = list(itertools.combinations(V, 3))
    for t in itertools.product(range(3), repeat=P):
        W = [(x, t[x]) for x in range(P)]
        lits = []
        # T1(n0), n0 in W (class(n0) meets W at n0)
        for n0, n in itertools.combinations(W, 2):
            lits.append(R(n0, n))
        # T1(u), u not in W but coincident with n0 in W
        if use_t1_coinc:
            for u in V:
                if u in W:
                    continue
                for n0 in W:
                    if n0[0] == u[0]:
                        continue
                    z = pool.id(('T1c', t, u, n0))
                    lits.append(z)
                    cls.append([-z, C(u, n0)])
                    cls.append([-z] + [R(u, n) for n in W])
        # T2(u, v)
        if use_t2:
            for u, v in cross:
                z = pool.id(('T2', t, u, v))
                lits.append(z)
                cls.append([-z, E(u, v)])
                cls.append([-z] + [R(u, n) for n in W if n != u])
                cls.append([-z] + [R(v, n) for n in W if n != v])
                memb = []
                triv = False
                for n in W:
                    for g in (u, v):
                        m = mem(g, n)
                        if m is True:
                            triv = True
                        elif m is not None:
                            memb.append(m)
                if not triv:
                    cls.append([-z] + memb)
        # T3(T), any three distinct vertices
        for T in triples:
            z = pool.id(('T3', t, T))
            lits.append(z)
            for a, b in itertools.combinations(T, 2):
                cls.append([-z, R(a, b)])
            for q in T:
                cls.append([-z] + [R(q, n) for n in W if n != q])
        if selectors:
            lits = lits + [-pool.id(('sel', t))]
        cls.append(lits)
    nimg = 0
    if with_core:
        for img in core_images(CORE):
            cls.append([-E(a, b) for a, b in sorted(img)])
            nimg += 1
    return cls, pool, nimg


def decode(model, pool):
    ms = set(l for l in model if l > 0)
    Es = [k for k in itertools.combinations(V, 2) if k[0][0] != k[1][0] and pool.id(('E',) + k) in ms]
    Cs = [k for k in itertools.combinations(V, 2) if k[0][0] != k[1][0] and pool.id(('C',) + k) in ms]
    return Es, Cs


def contains_core_image(Es, imgs):
    S = set(Es)
    return any(img <= S for img in imgs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=os.path.dirname(os.path.abspath(__file__)))
    a = ap.parse_args()
    res = {}
    t0 = time.time()
    # main run: all rules + core
    cls, pool, nimg = build()
    nv = max(abs(l) for c in cls for l in c)
    with open(os.path.join(a.out, 'indep_p3_all_rules_core.cnf'), 'w') as f:
        f.write(f'p cnf {nv} {len(cls)}\n')
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')
    runs = {}
    for sname in ('cadical195', 'glucose4', 'minisat22', 'lingeling'):
        try:
            with Solver(name=sname, bootstrap_with=cls) as s:
                runs[sname] = 'SAT' if s.solve() else 'UNSAT'
        except Exception as ex:  # noqa
            runs[sname] = f'error {ex}'
    res['main_all_rules_with_core'] = {'vars': nv, 'clauses': len(cls), 'core_images': nimg, 'runs': runs}
    # sanity: without the core it should be SAT, and every model must contain a core image
    cls0, pool0, _ = build(with_core=False)
    imgs = core_images(CORE)
    with Solver(name='cadical195', bootstrap_with=cls0) as s:
        n_models = 0
        all_contain = True
        examples = []
        while n_models < 200 and s.solve():
            m = s.get_model()
            Es, Cs = decode(m, pool0)
            n_models += 1
            if not contains_core_image(Es, imgs):
                all_contain = False
            if len(examples) < 3:
                examples.append({'E': Es, 'C': Cs})
            # block this (E, C) assignment
            blk = [-pool0.id(('E',) + k) for k in Es] + [pool0.id(('E',) + k) for k in itertools.combinations(V, 2)
                                                          if k[0][0] != k[1][0] and k not in set(Es)]
            blk += [-pool0.id(('C',) + k) for k in Cs] + [pool0.id(('C',) + k) for k in itertools.combinations(V, 2)
                                                           if k[0][0] != k[1][0] and k not in set(Cs)]
            s.add_clause(blk)
    res['no_core_sanity'] = {'models_enumerated': n_models, 'cap': 200, 'all_contain_core_image': all_contain,
                             'examples': [{'E': [[list(p) for p in e] for e in ex['E']],
                                           'C': [[list(p) for p in c] for c in ex['C']]} for ex in examples]}
    # ablations: drop one rule at a time, and no rules at all
    abl = {}
    for r in ALL_RULES + ('ALL',):
        rules = () if r == 'ALL' else tuple(x for x in ALL_RULES if x != r)
        c2, _, _ = build(rules=rules)
        with Solver(name='cadical195', bootstrap_with=c2) as s:
            abl['drop_' + r] = 'SAT' if s.solve() else 'UNSAT'
    res['ablation_with_core'] = abl
    # minimal rule sets: try all subsets (2^8 = 256) quickly
    minimal = []
    unsat_sets = []
    for k in range(len(ALL_RULES) + 1):
        for sub in itertools.combinations(ALL_RULES, k):
            if any(set(m) <= set(sub) for m in minimal):
                continue
            c2, _, _ = build(rules=sub)
            with Solver(name='cadical195', bootstrap_with=c2) as s:
                if not s.solve():
                    minimal.append(sub)
    res['minimal_rule_subsets_for_unsat_with_core'] = [list(m) for m in minimal]
    res['elapsed_s'] = round(time.time() - t0, 1)
    json.dump(res, open(os.path.join(a.out, 'indep_p3.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'no_core_sanity'}, indent=1))
    print(json.dumps({k: v for k, v in res['no_core_sanity'].items() if k != 'examples'}))


if __name__ == '__main__':
    main()
