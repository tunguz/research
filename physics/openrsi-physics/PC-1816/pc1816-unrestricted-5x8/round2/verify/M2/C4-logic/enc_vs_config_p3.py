#!/usr/bin/env python3
"""Verifier C4-logic: compare my independent coverage encoding (indep_p3.build, rules off, per-word
selectors) with the track's semantic definition cmodel.Config (class-level credited exclusions,
groups T1 for all u, T2 for all edges, T3 for all valid triples) on random class-uniform
configurations at P = 3.  complete: Config covers word => my encoding can cover it.
sound: my encoding covers word => Config covers it."""
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_p3 as I  # noqa: E402

TRACK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'coincident'))
sys.path.insert(1, TRACK)
import cmodel as M  # noqa: E402

from pysat.solvers import Solver  # noqa: E402

P = 3
V = I.V


def random_config(rng):
    # random coincidence classes with at most one vertex per setting
    verts = V[:]
    rng.shuffle(verts)
    classes = []
    for v in verts:
        if rng.random() < 0.45 and classes:
            cand = [c for c in classes if all(w[0] != v[0] for w in c)]
            if cand:
                rng.choice(cand).append(v)
                continue
        classes.append([v])
    cid = {v: k for k, c in enumerate(classes) for v in c}
    C = [I.k2(a, b) for c in classes for a, b in itertools.combinations(c, 2)]
    # class-level orthogonality
    pe = rng.choice([0.15, 0.25, 0.35, 0.5])
    orth = set()
    for A, B in itertools.combinations(range(len(classes)), 2):
        if rng.random() < pe:
            orth.add((A, B))
    E = []
    for u, v in itertools.combinations(V, 2):
        if u[0] == v[0]:
            continue
        A, B = sorted((cid[u], cid[v]))
        if A != B and (A, B) in orth:
            E.append(I.k2(u, v))
    return E, C


def config_covered(E, C):
    cfg = M.Config(P, E, C)
    groups = [[u] for u in V] + [list(p) for p in E]
    for T in itertools.combinations(V, 3):
        if cfg.group_valid(list(T)):
            groups.append(list(T))
    cov = set()
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        if any(cfg.excluded(word, g) for g in groups):
            cov.add(t)
    return cov


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = random.Random(20261207)
    cls, pool, _ = I.build(rules=(), with_core=False, selectors=True)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    stats = {'samples': n, 'word_tests': 0, 'complete_fail': 0, 'sound_fail': 0, 'covered_words': 0,
             'samples_with_coincidence': 0, 'fails': []}
    with Solver(name='cadical195', bootstrap_with=cls) as s:
        for k in range(n):
            E, C = random_config(rng)
            if C:
                stats['samples_with_coincidence'] += 1
            Es, Cs = set(E), set(C)
            assum = [pool.id(('E',) + p) if p in Es else -pool.id(('E',) + p) for p in cross]
            assum += [pool.id(('C',) + p) if p in Cs else -pool.id(('C',) + p) for p in cross]
            cov = config_covered(E, C)
            stats['covered_words'] += len(cov)
            for t in itertools.product(range(3), repeat=P):
                mine = s.solve(assumptions=assum + [pool.id(('sel', t))])
                stats['word_tests'] += 1
                if (t in cov) and not mine:
                    stats['complete_fail'] += 1
                    stats['fails'].append({'kind': 'complete', 'E': E, 'C': C, 'word': t})
                if mine and (t not in cov):
                    stats['sound_fail'] += 1
                    if len(stats['fails']) < 20:
                        stats['fails'].append({'kind': 'sound', 'E': E, 'C': C, 'word': t})
    json.dump(stats, open(os.path.join(HERE, 'enc_vs_config_p3.json'), 'w'), indent=1, default=list)
    print(json.dumps({k: v for k, v in stats.items() if k != 'fails'}))


if __name__ == '__main__':
    main()
