#!/usr/bin/env python3
"""Audit of the lex-leader premises for the coincident-ray CNF (track M2).

Checks, for cmodel.build(P, B, coinc=True, tri_extra=True, general_t3=True):
  1. every non-cardinality base clause is mapped onto a base clause by each of the 11 generators
     used in nonmax/symbreak.py (adjacent outcome transpositions in each setting, adjacent setting
     transpositions), acting on ALL named variables (e, c, s, sz, g1, g2, g3, gd, srv, zz, cw, dw);
  2. the cardinality clauses mention, besides their own auxiliary variables, exactly the set of all
     Bob-group variables (which every generator permutes), and behave as "at most B" on random
     assignments (unit propagation + SAT checks);
  3. the image clauses of the cores (optional --b2 / --state) are closed under the generators.
usage: audit_c.py [--P 4] [--B 11] [--b2] [--state S --cert-dir D]
"""
import argparse
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M  # noqa: E402


def generators(P):
    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)
    return gens


def map_name(key, s, P):
    t = key[0]
    if t in ('e', 'c', 's', 'g2'):
        return (t,) + M.vk(s(key[1]), s(key[2]))
    if t == 'sz':
        return ('sz', s(key[1]), s(key[2]), s(key[3]))
    if t in ('g1', 'gd', 'srv'):
        return (t, s(key[1]))
    if t == 'g3':
        return ('g3',) + tuple(sorted(s(v) for v in key[1:]))
    if t == 'zz':
        return ('zz', s(key[1]), s(key[2]))
    if t in ('cw', 'dw'):
        word = key[1]
        img = [None] * P
        for x in range(P):
            y, j = s((x, word[x]))
            img[y] = j
        img = tuple(img)
        if t == 'cw':
            return ('cw', img, s(key[2]))
        return ('dw', img, tuple(sorted(s(v) for v in key[2])))
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--b2', action='store_true')
    ap.add_argument('--state', default=None)
    ap.add_argument('--cert-dir', default=None)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    P, B = a.P, a.B
    clauses, pool, info = M.build(P, B, coinc=True, tri_extra=True, general_t3=True)
    id2 = {v: k for k, v in pool.obj2id.items()}
    tags = info['tags']
    base = [frozenset(c) for c, t in zip(clauses, tags) if t != 'CARD']
    card = [c for c, t in zip(clauses, tags) if t == 'CARD']
    baseset = set(base)
    gens = generators(P)
    res = {'P': P, 'B': B, 'base_noncard_clauses': len(base), 'distinct': len(baseset), 'card_clauses': len(card)}
    bad = 0
    for g in gens:
        s = lambda w, g=g: g.get(tuple(w), tuple(w))
        vmap = {}
        for vid, key in id2.items():
            nk = map_name(key, s, P)
            if nk is not None:
                assert nk in pool.obj2id, (key, nk)
                vmap[vid] = pool.obj2id[nk]
        # bijection on named variables
        assert len(set(vmap.values())) == len(vmap)
        for cl in base:
            img = frozenset((vmap[l] if l > 0 else -vmap[-l]) for l in cl)
            if img not in baseset:
                bad += 1
    res['generator_violations'] = bad
    # cardinality: named variables in CARD clauses
    named = set(pool.obj2id.values())
    cardvars = {abs(l) for c in card for l in c}
    named_in_card = {v for v in cardvars if v in id2 and id2[v][0] in ('g1', 'g2', 'g3')}
    others_named = {v for v in cardvars if v in id2 and id2[v][0] not in ('g1', 'g2', 'g3')}
    allg = set(info['allgroups'])
    res['card_named_vars_equal_all_groups'] = (named_in_card == allg) and not others_named
    # cardinality semantics on random assignments
    from pysat.solvers import Solver
    rng = random.Random(5)
    ok = True
    with Solver(name='cadical195', bootstrap_with=card) as sv:
        G = sorted(allg)
        for trial in range(300):
            k = rng.choice([B - 1, B, B + 1, B + 2]) if trial % 3 else rng.randint(0, len(G))
            k = max(0, min(k, len(G)))
            on = set(rng.sample(G, k))
            assum = [v if v in on else -v for v in G]
            r = sv.solve(assumptions=assum)
            if r != (k <= B):
                ok = False
    res['card_semantics_ok_300'] = ok
    # images closed under generators
    if a.b2 or a.state:
        sys.argv = ['x']
        import final_c
        ns = argparse.Namespace(b2=a.b2, state=a.state, cert_dir=a.cert_dir)
        cores, src = final_c.load_cores(ns)
        imgs = set()
        for core in cores:
            for img in M.images(core, P):
                imgs.add(img)
        nb = 0
        for g in gens:
            s = lambda w, g=g: g.get(tuple(w), tuple(w))
            for (E, C, N) in imgs:
                mp = lambda S: frozenset(M.vk(s(p[0]), s(p[1])) for p in S)
                if (mp(E), mp(C), mp(N)) not in imgs:
                    nb += 1
        res['image_sets'] = len(imgs)
        res['image_generator_violations'] = nb
    print(json.dumps(res))
    if a.out:
        json.dump(res, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
