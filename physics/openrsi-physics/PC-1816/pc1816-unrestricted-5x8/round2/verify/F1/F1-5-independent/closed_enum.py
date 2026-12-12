#!/usr/bin/env python3
"""Independent enumeration of closed word sets (intersections of generator masks)
with at least THETA words, for the F1-5 check.  Uses only cfg_exact.npz.

Two independent algorithms:
  bfs : orbit representatives under the 72-element group, canonical form taken on
        the (closed) GENERATOR set E = elig(T) (the track canonicalised word sets).
  lcm : symmetry-free enumeration of all closed generator sets with support >= THETA
        by prefix-preserving closure extension (LCM algorithm for closed itemsets),
        then the number of orbits by Burnside's lemma with the exact group.
Usage: closed_enum.py bfs|lcm THETA
"""
import os
import sys
import time
import json

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def load():
    d = np.load(os.path.join(HERE, 'cfg_exact.npz'))
    return d['masks'], d['gen_perms'], d['word_perms']


def run_bfs(theta):
    M, GP, WP = load()
    ng, NW = M.shape
    invgp = np.array([np.argsort(g) for g in GP])          # img = E[invgp]
    notM = ~M

    def elig(T):
        return ~((notM & T[None, :]).any(axis=1))

    def canon(E):
        imgs = E[invgp]                                    # 72 x ng
        pk = np.packbits(imgs, axis=1)
        rows = [r.tobytes() for r in pk]
        k = min(range(len(rows)), key=lambda i: rows[i])
        return rows[k], imgs[k]

    t0 = time.time()
    reps = {}
    frontier = []
    for g in range(ng):
        T = M[g]
        if T.sum() >= theta:
            E = elig(T)
            k, Ec = canon(E)
            if k not in reps:
                reps[k] = Ec
                frontier.append(Ec)
    lvl = 0
    while frontier:
        new = []
        for E in frontier:
            T = np.logical_and.reduce(M[E], axis=0)
            X = M & T[None, :]
            sz = X.sum(axis=1)
            for g in np.nonzero((sz >= theta) & (~E))[0]:
                T2 = X[g]
                E2 = elig(T2)
                k, Ec = canon(E2)
                if k not in reps:
                    reps[k] = Ec
                    new.append(Ec)
        lvl += 1
        print('level', lvl, 'new', len(new), 'total', len(reps), '%.0fs' % (time.time() - t0), flush=True)
        frontier = new
    Es = np.array(list(reps.values()))
    sizes = np.array([int(np.logical_and.reduce(M[E], axis=0).sum()) for E in Es])
    # stabiliser orders
    stab = np.array([int(sum(np.array_equal(E[ig], E) for ig in invgp)) for E in Es])
    order = np.argsort(-sizes, kind='stable')
    Es, sizes, stab = Es[order], sizes[order], stab[order]
    np.savez_compressed(os.path.join(HERE, 'closed_reps_%d.npz' % theta), E=Es, sizes=sizes, stab=stab)
    from collections import Counter
    res = {'theta': theta, 'n_orbits': int(len(Es)), 'n_sets_total': int(sum(72 // s for s in stab)),
           'max_size': int(sizes.max()), 'size_hist_100': {str(k): v for k, v in sorted(Counter((s // 100) * 100 for s in sizes.tolist()).items())},
           'stabiliser_hist': {str(k): v for k, v in sorted(Counter(stab.tolist()).items())},
           'time_s': time.time() - t0}
    json.dump(res, open(os.path.join(HERE, 'closed_bfs_%d.json' % theta), 'w'), indent=1)
    print(json.dumps(res))


def run_lcm(theta):
    M, GP, WP = load()
    ng, NW = M.shape
    # python big ints for word sets
    def toint(b):
        x = 0
        for i in np.nonzero(b)[0]:
            x |= 1 << int(i)
        return x
    Mi = [toint(M[g]) for g in range(ng)]
    FULL = (1 << NW) - 1
    t0 = time.time()
    found = []        # generator sets as python ints

    def elig_int(T):
        E = 0
        for g in range(ng):
            if T & ~Mi[g] & FULL == 0:
                E |= 1 << g
        return E

    # root: closure of the empty generator set = all words; elig(all) should be empty
    root_E = elig_int(FULL)
    assert root_E == 0
    sys.setrecursionlimit(10000)
    stack = [(0, FULL, -1)]       # (E, T, core)
    count = 0
    while stack:
        E, T, core = stack.pop()
        for i in range(core + 1, ng):
            if (E >> i) & 1:
                continue
            T2 = T & Mi[i]
            if T2.bit_count() < theta:
                continue
            # prefix-preserving test: no g < i outside E with T2 subset of M_g
            ok = True
            for g in range(i):
                if not (E >> g) & 1 and (T2 & ~Mi[g]) & FULL == 0:
                    ok = False
                    break
            if not ok:
                continue
            E2 = E | (1 << i)
            for g in range(i + 1, ng):
                if not (E2 >> g) & 1 and (T2 & ~Mi[g]) & FULL == 0:
                    E2 |= 1 << g
            found.append(E2)
            stack.append((E2, T2, i))
        count += 1
        if count % 20000 == 0:
            print('nodes', count, 'found', len(found), '%.0fs' % (time.time() - t0), flush=True)
    print('LCM done: closed sets', len(found), '%.0fs' % (time.time() - t0), flush=True)
    # Burnside
    A = np.zeros((len(found), ng), dtype=bool)
    for r, E in enumerate(found):
        x = E
        while x:
            low = x & -x
            A[r, low.bit_length() - 1] = True
            x ^= low
    assert len(set(found)) == len(found)
    invgp = np.array([np.argsort(g) for g in GP])
    fix = [int((A[:, ig] == A).all(axis=1).sum()) for ig in invgp]
    norb = sum(fix) / len(GP)
    # closure under the group (every image of a found set is found)
    keyset = set(r.tobytes() for r in np.packbits(A, axis=1))
    closed_ok = True
    for ig in invgp:
        B = np.ascontiguousarray(A[:, ig])
        if any(r.tobytes() not in keyset for r in np.packbits(B, axis=1)):
            closed_ok = False
            break
    res = {'theta': theta, 'n_closed_sets': len(found), 'burnside_orbits': norb, 'fix_counts': fix,
           'family_closed_under_group': closed_ok, 'time_s': time.time() - t0}
    json.dump(res, open(os.path.join(HERE, 'closed_lcm_%d.json' % theta), 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    mode, theta = sys.argv[1], int(sys.argv[2])
    if mode == 'bfs':
        run_bfs(theta)
    else:
        run_lcm(theta)
