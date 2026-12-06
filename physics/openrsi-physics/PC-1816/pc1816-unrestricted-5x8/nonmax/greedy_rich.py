#!/usr/bin/env python3
"""Grow realizable G-adjacency graphs greedily by steered-basis coverage.

Each trajectory keeps an exact numerical realization (Alice bases + state).
At every step it ranks the admissible new adjacencies by the gain in words
covered by the best <= B steered-basis Bob settings (greedy max-coverage) and
adds the first one that stays realizable (warm start from the current
realization, then a few random restarts).  The final configuration is scored
by the any-POVM column generation at its own state (../search machinery).
"""
import itertools
import json
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

import real3 as R3

P = 5
B = 8
V = [(x, i) for x in range(P) for i in range(3)]
WORDS = list(itertools.product(range(3), repeat=P))


def adjacency(E):
    adj = {v: set() for v in V}
    for u, v in E:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def groups_of(E, adj):
    gs = [(u,) for u in V] + [tuple(e) for e in E]
    for T in itertools.combinations(V, 3):
        if len({t[0] for t in T}) == 3 and all(b in adj[a] for a, b in itertools.combinations(T, 2)):
            gs.append(T)
    return gs


def excl_mask(g, adj):
    m = 0
    for k, w in enumerate(WORDS):
        t = {(x, w[x]) for x in range(P)}
        nb = lambda q: bool(adj[q] & t)
        if len(g) == 1:
            ok = g[0] in t and nb(g[0])
        elif len(g) == 2:
            ok = nb(g[0]) and nb(g[1]) and (g[0] in t or g[1] in t)
        else:
            ok = all(nb(q) for q in g)
        if ok:
            m |= 1 << k
    return m


def coverage(E):
    adj = adjacency(E)
    masks = [excl_mask(g, adj) for g in groups_of(E, adj)]
    cov = 0
    for _ in range(B):
        best = max(masks, key=lambda m: bin(m & ~cov).count('1'))
        cov |= best
    return bin(cov).count('1')


def admissible(E, adj, u, v):
    if u[0] == v[0] or v in adj[u]:
        return False
    if sum(1 for w in adj[u] if w[0] == v[0]) >= 2 or sum(1 for w in adj[v] if w[0] == u[0]) >= 2:
        return False
    # C4: u and some w != v already share a neighbour, with w ~ v
    for w in adj[v]:
        if w != u and (adj[u] & adj[w]) - {v}:
            return False
    for w in adj[u]:
        if w != v and (adj[v] & adj[w]) - {u}:
            return False
    between = sum(1 for a in V if a[0] == u[0] for b in adj[a] if b[0] == v[0])
    if between >= 5:
        return False
    return True


def realize(E, z0, seed, tries=4):
    pb = R3.Problem(P, E)
    starts = [z0] if z0 is not None else []
    rng = np.random.default_rng(seed)
    starts += [pb.start(rng) for _ in range(tries)]
    for z in starts:
        r = least_squares(pb.fun, z, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=1500)
        if 2 * r.cost < R3.TOL and not degenerate(r.x):
            return r.x
    return None


def degenerate(z, tol=1e-3):
    """Coincident rays across settings, or a state pinned at the conditioning bound."""
    U, g, _ = R3.unpack(z, P)
    if np.max(np.abs(np.tanh(z[-2:]))) > 0.995:
        return True
    vecs = [(x, U[x][:, i] / np.linalg.norm(U[x][:, i])) for x in range(P) for i in range(3)]
    for (x, u), (y, v) in itertools.combinations(vecs, 2):
        if x != y and abs(np.vdot(u, v)) > 1 - tol:
            return True
    return False


def trajectory(seed):
    rng = np.random.default_rng(seed)
    E = []
    z = realize(E, None, seed)
    cov = 0
    fails = set()
    while True:
        adj = adjacency(E)
        cands = [(u, v) for u, v in itertools.combinations(V, 2)
                 if (u, v) not in fails and admissible(E, adj, u, v)]
        if not cands:
            break
        rng.shuffle(cands)
        scored = sorted(((coverage(E + [c]), k, c) for k, c in enumerate(cands)), reverse=True)
        added = False
        for sc, _, c in scored[:12]:
            z2 = realize(E + [c], z, seed + len(E) * 7919)
            if z2 is not None:
                E.append(c)
                z = z2
                cov = sc
                added = True
                break
            fails.add(c)
        if not added:
            break
    U, g, _ = R3.unpack(z, P)
    return {'seed': seed, 'edges': E, 'cov8': cov, 'g': g.tolist(),
            'U_re': np.real(U).tolist(), 'U_im': np.imag(U).tolist()}


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    out = []
    t0 = time.time()
    with Pool(workers) as pool:
        for res in pool.imap_unordered(trajectory, range(1000, 1000 + n)):
            out.append(res)
            print(f'[{time.time()-t0:6.0f}s] seed {res["seed"]}: {len(res["edges"])} edges, '
                  f'steered-basis coverage with {B} settings {res["cov8"]}/243', flush=True)
            json.dump(out, open('results/greedy_rich.json', 'w'))
