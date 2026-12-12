#!/usr/bin/env python3
"""Soundness control for closure_check.closure (verifier C5-independent).

Builds random REALIZABLE configurations in exact integer arithmetic with a non-diagonal PD metric
K = [[2,1,0],[1,3,1],[0,1,4]] (det 18): per setting a K-orthogonal integer basis
  v1 (chosen to create relations with earlier vectors: w x r, K w, adj(K) w, or w itself = repeated ray),
  v2 = (K v1) x w'  (so v2 is K-orthogonal to v1 and Euclidean-orthogonal to w'),
  v3 = adj(K) (v1 x v2).
All exact Euclidean orthogonalities across settings are collected as edges; the closure must NOT
derive a contradiction on the full edge set or on random subsets (a refutation would expose an
unsound rule).  writes closure_soundness_control.json
"""
import json
import os
import random

from closure_check import closure

K = [[2, 1, 0], [1, 3, 1], [0, 1, 4]]
ADJ = [[11, -4, 1], [-4, 8, -2], [1, -2, 5]]     # adj(K) = det(K) K^{-1}, det = 18


def mv(M, v):
    return [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def main():
    assert all(sum(K[i][k] * ADJ[k][j] for k in range(3)) == (18 if i == j else 0) for i in range(3) for j in range(3))
    rnd = random.Random(12345)
    trials = refuted_full = refuted_sub = 0
    edge_counts = []
    repeated_rays = 0
    for t in range(3000):
        vecs = {}
        ok = True
        for x in range(4):
            prev = [vecs[k] for k in vecs]
            r = [rnd.randint(-3, 3) for _ in range(3)]
            if not prev:
                v1 = [rnd.randint(-3, 3) for _ in range(3)]
            else:
                w = rnd.choice(prev)
                kind = rnd.choice(['cross', 'K', 'adj', 'same'])
                v1 = {'cross': cross(w, r), 'K': mv(K, w), 'adj': mv(ADJ, w), 'same': list(w)}[kind]
            if prev and rnd.random() < 0.8:
                w2 = rnd.choice(prev)
            else:
                w2 = [rnd.randint(-3, 3) for _ in range(3)]
            v2 = cross(mv(K, v1), w2)
            v3 = mv(ADJ, cross(v1, v2))
            if any(all(c == 0 for c in v) for v in (v1, v2, v3)):
                ok = False
                break
            assert dot(v1, mv(K, v2)) == 0 and dot(v1, mv(K, v3)) == 0 and dot(v2, mv(K, v3)) == 0
            for i, v in enumerate((v1, v2, v3)):
                vecs[(x, i)] = v
        if not ok:
            continue
        trials += 1
        keys = sorted(vecs)
        E = [(u, v) for a, u in enumerate(keys) for v in keys[a + 1:] if u[0] != v[0] and dot(vecs[u], vecs[v]) == 0]
        # repeated rays across settings (parallel vectors)
        repeated_rays += sum(1 for a, u in enumerate(keys) for v in keys[a + 1:]
                             if u[0] != v[0] and all(c == 0 for c in cross(vecs[u], vecs[v])))
        edge_counts.append(len(E))
        if closure(4, E)[0]:
            refuted_full += 1
            print('REFUTED a realizable configuration!', vecs, E)
        sub = [e for e in E if rnd.random() < 0.7]
        if closure(4, sub)[0]:
            refuted_sub += 1
    res = {'K': K, 'trials': trials, 'refuted_full': refuted_full, 'refuted_subsets': refuted_sub,
           'mean_edges': sum(edge_counts) / max(1, len(edge_counts)), 'max_edges': max(edge_counts),
           'configs_with_>=8_edges': sum(1 for e in edge_counts if e >= 8),
           'repeated_ray_pairs_total': repeated_rays}
    print(json.dumps(res))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'closure_soundness_control.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
