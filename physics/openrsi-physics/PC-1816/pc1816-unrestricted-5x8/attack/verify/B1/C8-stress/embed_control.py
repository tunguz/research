#!/usr/bin/env python3
"""Positive control for the certified cores: no certified (hence unrealizable) edge set may embed
into the G-adjacency graph of a KNOWN realizable configuration.

Realizable configurations used: G = I (maximally entangled state, K = I), Alice settings = all
orthonormal bases of a ray library (search/library_sweep.py: e57, u8, gauss, gauss2, real2, u12).
At G = I the steered vectors are conj(phi); each basis is K-orthonormal and an edge is ordinary
orthogonality between rays of different bases.  Settings map injectively (embed.py semantics).
For certificates flagged distinct_rays, an embedding only counts if all rays of the image settings
are pairwise distinct (enumerated exhaustively with a cap).

usage: embed_control.py OUT.json CERT_DIR [libs...]
"""
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'search'))
from library_sweep import library, bases_of  # noqa: E402


def lib_graph(name):
    rays = library(name)
    bases = bases_of(rays)
    R = np.array(rays)
    O = np.abs(R.conj() @ R.T) < 1e-9
    edges = []
    for x, bx in enumerate(bases):
        for y, by in enumerate(bases):
            if y <= x:
                continue
            for i, ri in enumerate(bx):
                for j, rj in enumerate(by):
                    if O[ri, rj]:
                        edges.append(((x, i), (y, j)))
    return rays, bases, edges


def all_embeddings(core, graph, cap=200000):
    gadj = {}
    for u, v in graph:
        gadj.setdefault(u, set()).add(v)
        gadj.setdefault(v, set()).add(u)
    cverts = sorted({w for e in core for w in e}, key=lambda w: -sum(1 for e in core if w in e))
    cadj = {}
    for u, v in core:
        cadj.setdefault(u, set()).add(v)
        cadj.setdefault(v, set()).add(u)
    gparts = sorted({w[0] for w in gadj})
    vm, pm, used = {}, {}, set()
    count = [0]

    def rec(k):
        if count[0] >= cap:
            return
        if k == len(cverts):
            count[0] += 1
            yield dict(vm), dict(pm)
            return
        c = cverts[k]
        parts = [pm[c[0]]] if c[0] in pm else [p for p in gparts if p not in pm.values()]
        for p in parts:
            newpart = c[0] not in pm
            for i in range(3):
                t = (p, i)
                if t in used:
                    continue
                if not all((vm[d] in gadj.get(t, ())) for d in cadj[c] if d in vm):
                    continue
                vm[c] = t
                used.add(t)
                if newpart:
                    pm[c[0]] = p
                yield from rec(k + 1)
                del vm[c]
                used.discard(t)
                if newpart:
                    del pm[c[0]]

    yield from rec(0)


def main():
    out, cdir = sys.argv[1], sys.argv[2]
    libs = sys.argv[3:] or ['e57', 'u8', 'gauss', 'gauss2', 'real2']
    certs = []
    for fn in sorted(os.listdir(cdir)):
        if fn.endswith('.json'):
            c = json.load(open(os.path.join(cdir, fn)))
            certs.append((fn, [tuple(map(tuple, e)) for e in c['edges']], bool(c['assumptions'].get('distinct_rays'))))
    report = {}
    for name in libs:
        rays, bases, edges = lib_graph(name)
        hits = []
        for fn, core, dr in certs:
            found = None
            for vm, pm in all_embeddings(core, edges):
                if dr:
                    rr = [bases[p][i] for p in pm.values() for i in range(3)]
                    if len(set(rr)) < len(rr):
                        continue  # coincident rays: outside the certified statement
                found = {'vertex_map': [[list(k), list(v)] for k, v in vm.items()]}
                break
            if found is not None:
                hits.append({'cert': fn, 'distinct_rays': dr, **found})
        report[name] = {'rays': len(rays), 'bases': len(bases), 'graph_edges': len(edges),
                        'certs_tested': len(certs), 'embeddings_found': hits}
        print(name, len(rays), 'rays', len(bases), 'bases', len(edges), 'edges; certified cores embedded:',
              len(hits), [h['cert'] for h in hits], flush=True)
        json.dump(report, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
