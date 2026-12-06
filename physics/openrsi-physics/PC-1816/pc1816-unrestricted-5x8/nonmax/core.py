#!/usr/bin/env python3
"""Deletion filter: shrink an unrealizable edge set to a minimal unrealizable core."""
import json
import sys

import numpy as np

import realize as R


def realizable(edges, starts=12, seed=1):
    P = 1 + max(max(u[0], v[0]) for u, v in edges)
    P = max(P, 2)
    ok, z, c = R.realize(edges, P=P, starts=starts, seed=seed, tol=1e-20)
    return ok, c


def relabel(edges):
    """Compress part indices to 0..k-1 (unused parts are dropped)."""
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges]


def core(edges, starts=12):
    edges = [tuple(map(tuple, e)) for e in edges]
    ok, c = realizable(relabel(edges), starts)
    if ok:
        return None
    k = 0
    while k < len(edges):
        trial = edges[:k] + edges[k + 1:]
        ok, c = realizable(relabel(trial), starts)
        if not ok:
            edges = trial
        else:
            k += 1
    return edges


if __name__ == '__main__':
    sols = json.load(open(sys.argv[1]))
    idx = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    C = core(sols[idx]['edges'])
    print('core:', C)
    if C:
        ok, c = realizable(relabel(C), starts=40)
        print('recheck with 40 starts: realizable', ok, 'residual^2', c)
