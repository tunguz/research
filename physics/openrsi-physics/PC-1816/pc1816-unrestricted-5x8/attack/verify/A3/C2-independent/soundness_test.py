#!/usr/bin/env python3
"""Semantic soundness test with exact rational realizations (verifier A3/C2-independent).

Build random REAL configurations with exact Fractions: K = diag(k1,k2,k3) positive integers
(including repeated eigenvalues and K = I), five settings of three pairwise K-orthogonal
vectors, built with structure (cross products with earlier vectors, K-power images of earlier
vectors, eigenvectors, optional exact copies of earlier rays) so that many cross-setting
orthogonalities and K-power proportionalities hold.  The exact graph of the realization is
every cross-setting pair with v_a . v_b == 0.  A sound checker must then
  * never report a contradiction (coincident mode always; distinct mode when all 15 rays are
    pairwise non-parallel), and
  * (own engine) derive only facts that hold exactly in the realization.
Both the independent engine (mp_engine) and the followup checker (find_obstruction) are tested.

Usage: python -B soundness_test.py N SEED
"""
import json
import os
import random
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(ROOT, 'followup'))
from mp_engine import Closure  # noqa: E402
from check_metric_power_cores import find_obstruction  # noqa: E402


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def kpow(K, j, v):
    return tuple(Fr(K[i]) ** j * v[i] for i in range(3))


def iszero(v):
    return all(c == 0 for c in v)


def parallel(u, v):
    return iszero(cross(u, v))


def normalize(v):
    # scale to primitive-ish form to keep numbers small (rays only matter)
    from math import gcd
    den = 1
    for c in v:
        den = den * Fr(c).denominator // gcd(den, Fr(c).denominator)
    w = [int(c * den) for c in v]
    g = 0
    for c in w:
        g = gcd(g, abs(c))
    g = g or 1
    return tuple(Fr(c // g) for c in w)


def rvec(rng, lo=-3, hi=3):
    while True:
        v = tuple(Fr(rng.randint(lo, hi)) for _ in range(3))
        if not iszero(v):
            return v


def build(rng, K, P=5, allow_copy=False):
    vecs = []
    for x in range(P):
        prev = list(vecs)
        v1 = None
        for _ in range(20):
            o = rng.random()
            if prev and o < 0.30 and len(prev) >= 2:
                w1, w2 = rng.sample(prev, 2)
                v1 = cross(w1, w2)
            elif prev and o < 0.55:
                v1 = cross(rng.choice(prev), rvec(rng))
            elif prev and o < 0.75:
                v1 = kpow(K, rng.choice([-2, -1, 1, 2]), rng.choice(prev))
            elif prev and allow_copy and o < 0.82:
                v1 = rng.choice(prev)
            elif o < 0.90:
                v1 = tuple(Fr(int(i == rng.randrange(3))) for i in range(3))
            else:
                v1 = rvec(rng)
            if not iszero(v1):
                break
        if v1 is None or iszero(v1):
            v1 = rvec(rng)
        v1 = normalize(v1)
        Kv1 = kpow(K, 1, v1)
        v2 = None
        for _ in range(20):
            o = rng.random()
            if prev and o < 0.5:
                v2 = cross(Kv1, rng.choice(prev))
            elif prev and o < 0.75:
                v2 = cross(Kv1, kpow(K, rng.choice([-2, -1, 1, 2]), rng.choice(prev)))
            elif prev and o < 0.85 and len(prev) >= 1:
                # aim the third vector: v3 = K^-1 (v1 x v2) orthogonal to w  <=>  w.K^-1(v1 x v2) = 0
                # <=>  v2 . (K^-1 w x v1) = 0 ; combined with v2 . K v1 = 0
                w = rng.choice(prev)
                v2 = cross(Kv1, cross(kpow(K, -1, w), v1))
            else:
                v2 = cross(Kv1, rvec(rng))
            if not iszero(v2):
                break
        if v2 is None or iszero(v2):
            v2 = cross(Kv1, rvec(rng))
            if iszero(v2):
                v2 = cross(Kv1, (Fr(1), Fr(2), Fr(5)))
        v2 = normalize(v2)
        v3 = normalize(kpow(K, -1, cross(v1, v2)))
        trip = [v1, v2, v3]
        rng.shuffle(trip)
        vecs.extend(trip)
    return vecs


def check_model(K, vecs):
    for x in range(len(vecs) // 3):
        for i in range(3):
            assert not iszero(vecs[3 * x + i])
            for j in range(i + 1, 3):
                assert dot(vecs[3 * x + i], kpow(K, 1, vecs[3 * x + j])) == 0


def holds(K, vecs, F):
    a, b, e = F['a'], F['b'], F['e']
    if F['kind'] == 'O':
        return dot(vecs[a], kpow(K, e, vecs[b])) == 0
    return parallel(vecs[a], kpow(K, e, vecs[b]))


def main():
    N, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    Ks = [(1, 1, 1), (1, 1, 4), (1, 4, 4), (1, 2, 3), (1, 4, 9), (2, 3, 5), (1, 1, 2), (1, 3, 3), (4, 1, 9)]
    stats = {'configs': 0, 'distinct_configs': 0, 'edges_total': 0, 'max_edges': 0,
             'own_contra_coinc': 0, 'own_contra_dist': 0, 'astra_contra_coinc': 0, 'astra_contra_dist': 0,
             'own_false_fact': 0, 'derived_P_nontrivial': 0, 'perp_facts': 0, 'perp_distinct_facts': 0,
             'trans_facts': 0, 'configs_with_nontrivial_P': 0}
    fails = []
    t = time.time()
    for it in range(N):
        K = rng.choice(Ks)
        allow_copy = rng.random() < 0.3
        vecs = build(rng, K, 5, allow_copy)
        check_model(K, vecs)
        n = len(vecs)
        edges = []
        for a in range(n):
            for b in range(a + 1, n):
                if a // 3 != b // 3 and dot(vecs[a], vecs[b]) == 0:
                    edges.append([[a // 3, a % 3], [b // 3, b % 3]])
        distinct = all(not parallel(vecs[a], vecs[b]) for a in range(n) for b in range(a + 1, n))
        stats['configs'] += 1
        stats['distinct_configs'] += distinct
        stats['edges_total'] += len(edges)
        stats['max_edges'] = max(stats['max_edges'], len(edges))
        for mode in ([False, True] if distinct else [False]):
            C = Closure(5, edges, 6, mode, stop_at_contradiction=False)
            C.run(max_rounds=60)
            if C.contra is not None:
                stats['own_contra_dist' if mode else 'own_contra_coinc'] += 1
                fails.append({'it': it, 'who': 'own', 'mode': mode, 'K': K, 'edges': edges,
                              'vecs': [[str(c) for c in v] for v in vecs]})
            bad = [F for F in C.facts if not holds(K, vecs, F)]
            if bad:
                stats['own_false_fact'] += 1
                fails.append({'it': it, 'who': 'own-fact', 'mode': mode, 'K': K, 'edges': edges,
                              'bad': [dict(F, prem=list(F['prem'])) for F in bad[:3]],
                              'vecs': [[str(c) for c in v] for v in vecs]})
            nontriv = [F for F in C.facts if F['kind'] == 'P' and F['rule'] != 'AX_SELF'
                       and not (F['a'] == F['b'] and F['e'] == 0)]
            stats['derived_P_nontrivial'] += len(nontriv)
            stats['configs_with_nontrivial_P'] += bool(nontriv)
            stats['perp_facts'] += sum(F['rule'] == 'PERP' for F in C.facts)
            stats['perp_distinct_facts'] += sum(F['rule'] == 'PERP' and F['inst'].get('ind') == 'distinct'
                                                for F in C.facts)
            stats['trans_facts'] += sum(F['rule'] == 'TRANS' for F in C.facts)
            ob = find_obstruction(5, edges, 6, mode)
            if ob is not None:
                stats['astra_contra_dist' if mode else 'astra_contra_coinc'] += 1
                fails.append({'it': it, 'who': 'astra', 'mode': mode, 'K': K, 'edges': edges, 'ob': str(ob),
                              'vecs': [[str(c) for c in v] for v in vecs]})
    stats['elapsed_s'] = time.time() - t
    out = {'N': N, 'seed': seed, 'stats': stats, 'fails': fails[:20]}
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'soundness_seed%d.json' % seed), 'w'), indent=1)
    print(json.dumps(stats, indent=1))


if __name__ == '__main__':
    main()
