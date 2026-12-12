#!/usr/bin/env python3
"""Positive control for the learned cores of the A3 5x8 loop (verifier A3/C1-stress).

Every library below is realized at the maximally entangled state G = I, which lies inside the
admissible region (s1 = s2 = s3 satisfies s1 < s2 + s3 and s1 <= 26 s3).  At G = I, G-adjacency
phi_u^* G phi_v = 0 is ordinary orthogonality.  So if a learned core (edge list on Alice settings
and outcomes) embeds into the orthogonality graph of library bases -- injective setting map,
injective outcome relabelling inside each setting, every core edge sent to an orthogonal pair
of rays from different bases -- that core is REALIZABLE inside the region, i.e. falsely blocked.

Numerical cores were blocked with coincident rays allowed, so any embedding refutes them.
Exact cores (kind 'exact') assume distinct rays; for them an embedding only counts when all
3k rays of the k chosen bases are pairwise distinct rays (stronger than needed).

Writes embed_results.json next to this file.  Exact orthogonality test |<r,s>| < 1e-9 on the
library's normalized algebraic vectors (entries roots of unity / small integers).
Usage: python -B embed_libraries.py
"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'search'))
from library_sweep import library, bases_of  # noqa: E402  (read-only import)

STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')
PRE = os.path.join(ROOT, 'attack/state/cegar5x8/preload_cores.json')


def real_analogue():
    """Standard basis + 4 sign copies of (1/3)[[1,2,2],[2,1,-2],[2,-2,1]] (followup/README)."""
    O = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]], float) / 3.0
    bases = [np.eye(3)]
    for s in [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]:
        bases.append(np.diag(s) @ O)
    rays = []
    idx = []
    for Bm in bases:
        row = []
        for k in range(3):
            v = Bm[:, k].astype(complex)
            v = v / np.linalg.norm(v)
            hit = None
            for t, r in enumerate(rays):
                if abs(abs(np.vdot(r, v)) - 1) < 1e-9:
                    hit = t
                    break
            if hit is None:
                rays.append(v)
                hit = len(rays) - 1
            row.append(hit)
        idx.append(tuple(row))
    return rays, idx


class Lib:
    def __init__(self, rays, bases):
        self.rays = np.array(rays)
        self.bases = [tuple(b) for b in bases]
        M = np.abs(self.rays.conj() @ self.rays.T)
        self.orth = M < 1e-9
        self.nb = len(self.bases)
        # nodes orthogonal to a ray: list of (b, j)
        self.orth_nodes = {r: [(b, j) for b in range(self.nb) for j in range(3) if self.orth[r, self.bases[b][j]]]
                           for r in range(len(self.rays))}


def embed(core, lib, distinct):
    verts = sorted({tuple(w) for e in core for w in e})
    adj = {v: set() for v in verts}
    for u, v in core:
        u, v = tuple(u), tuple(v)
        adj[u].add(v)
        adj[v].add(u)
    # BFS order from the max-degree vertex, components in turn
    order, seen = [], set()
    for s in sorted(verts, key=lambda w: -len(adj[w])):
        if s in seen:
            continue
        stack = [s]
        seen.add(s)
        while stack:
            c = stack.pop(0)
            order.append(c)
            for d in sorted(adj[c], key=lambda w: -len(adj[w])):
                if d not in seen:
                    seen.add(d)
                    stack.append(d)
    settings = sorted({v[0] for v in verts})
    vm, sm = {}, {}
    usedb = set()
    usedn = set()
    found = []

    def ok_distinct():
        rs = [r for x in settings for r in lib.bases[sm[x]]]
        return len(set(rs)) == len(rs)

    def rec(k):
        if found:
            return
        if k == len(order):
            if distinct and not ok_distinct():
                return
            found.append({str(v): [sm[v[0]], vm[v][1]] for v in order})
            return
        c = order[k]
        nbrs = [d for d in adj[c] if d in vm]
        if nbrs:
            r0 = lib.bases[vm[nbrs[0]][0]][vm[nbrs[0]][1]]
            cands = lib.orth_nodes[r0]
        else:
            cands = [(b, j) for b in range(lib.nb) for j in range(3)]
        x = c[0]
        for (b, j) in cands:
            if x in sm:
                if b != sm[x]:
                    continue
            else:
                if b in usedb:
                    continue
            if (b, j) in usedn:
                continue
            r = lib.bases[b][j]
            if not all(lib.orth[r, lib.bases[vm[d][0]][vm[d][1]]] for d in nbrs):
                continue
            newset = x not in sm
            vm[c] = (b, j)
            usedn.add((b, j))
            if newset:
                sm[x] = b
                usedb.add(b)
            rec(k + 1)
            del vm[c]
            usedn.discard((b, j))
            if newset:
                del sm[x]
                usedb.discard(b)
            if found:
                return

    rec(0)
    return found[0] if found else None


def main():
    st = json.load(open(STATE))
    pre = json.load(open(PRE))['cores']
    cores = []
    for i, c in enumerate(pre):
        cores.append(('pre', i, c['edges'], bool(c['exact']), c.get('source')))
    for i, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
        cores.append(('new', i, C, inf['kind'] == 'exact', inf['kind']))
    libs = {}
    for name in ['e57', 'gauss', 'real2', 'u8', 'gauss2', 'u12']:
        rays = library(name)
        libs[name] = Lib(rays, bases_of(rays))
    ra_rays, ra_idx = real_analogue()
    libs['real_analogue5'] = Lib(ra_rays, ra_idx)
    out = {'n_cores': len(cores), 'libraries': {}, 'hits': []}
    for name, lib in libs.items():
        t0 = time.time()
        hits = 0
        for src, i, C, ex, tag in cores:
            emb = embed(C, lib, distinct=ex)
            if emb is not None:
                hits += 1
                out['hits'].append({'lib': name, 'src': src, 'index': i, 'exact': ex, 'tag': tag,
                                    'edges': C, 'embedding': emb})
        out['libraries'][name] = {'rays': len(lib.rays), 'bases': lib.nb, 'hits': hits,
                                  'time_s': time.time() - t0}
        print(name, out['libraries'][name], flush=True)
        json.dump(out, open(os.path.join(HERE, 'embed_results.json'), 'w'), indent=1, default=list)
    print('total hits', len(out['hits']))


if __name__ == '__main__':
    main()
