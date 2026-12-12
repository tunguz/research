#!/usr/bin/env python3
"""Semantic (numerical) consistency check for the ball certificates of claim F2-3.

For small word sets T (all pairs of weighted words, and the minimal separated
triples), decide numerically whether G admits a decomposition G = sum_p X_p where
p runs over 'patterns' (one Alice ray chosen from each word of T) and X_p is PSD
and annihilates every chosen ray (X_p supported on the orthogonal complement of
the chosen rays).  This is the direct physical condition "one Bob setting
excludes every word of T" (rank-one refinement, each piece assigned to a ray of
each word), written without the line/plane abstraction.

Consistency requirement: a set T that the exact certificate calls *separated*
must be infeasible at every G of the ball; we test G = I/3 and random G with
||3G - I||_F = 0.8 r and 0.5 r.  Unseparated sets are reported for information.
Labels: numerical (Clarabel via cvxpy).
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')

import numpy as np
import cvxpy as cp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check_ball as icb      # noqa: E402  (my own independent module)


def to_c(x):                         # p + q sqrt(-3)
    return complex(x[0], x[1] * np.sqrt(3))


def setup(cert_path):
    cert = json.load(open(cert_path))
    U = icb.outcome_vectors()
    bases = [[tuple(icb.cj(x) for x in u) for u in B] for B in U]
    rays = [a for B in bases for a in B]
    basis_of = [x for x, B in enumerate(bases) for _ in B]
    tab = [[tuple(icb.from_omega_pair(z) for z in a) for a in B] for B in cert['ray_table']]
    tab_idx = [[icb.find_ray(rays, a) for a in B] for B in tab]
    words, weights = [], []
    for spec, wt in cert['weighted_words']:
        idx = tuple(tab_idx[x][o] for x, o in enumerate(spec))
        assert sorted(basis_of[i] for i in idx) == list(range(7))
        words.append(idx)
        weights.append(int(wt))
    # exact lines / incidences / masks (same as indep_check_ball)
    nr = len(rays)
    lines = []
    for i, j in itertools.combinations(range(nr), 2):
        v = tuple(icb.cj(x) for x in icb.bil_cross(rays[i], rays[j]))
        if not any(icb.parallel(v, w) for w in lines):
            lines.append(v)
    nl = len(lines)
    inc = [frozenset(s for s in range(nr) if icb.herm_inner(rays[s], v) == icb.Z0) for v in lines]
    Qs = []
    for a in rays:
        n = icb.herm_inner(a, a)
        Qs.append([[icb.sb((n[0], 0) if i == j else icb.Z0, icb.ml(a[i], icb.cj(a[j]))) for j in range(3)] for i in range(3)])
    masks = []
    for M in cert['separators']:
        K = [[icb.from_omega_pair(M[i][j]) for j in range(3)] for i in range(3)]
        m = 0
        for l, v in enumerate(lines):
            Kv = [icb.ad(icb.ad(icb.ml(K[i][0], v[0]), icb.ml(K[i][1], v[1])), icb.ml(K[i][2], v[2])) for i in range(3)]
            if icb.herm_inner(v, Kv)[0] >= 0:
                m |= 1 << l
        for p, Q in enumerate(Qs):
            if icb.psd_minors(icb.matmul(icb.matmul(Q, K), Q)):
                m |= 1 << (nl + p)
        masks.append(m)
    elig = []
    for w in words:
        e = 0
        S = set(w)
        for l in range(nl):
            if inc[l] & S:
                e |= 1 << l
        for s in S:
            e |= 1 << (nl + s)
        elig.append(e)

    def separated(T):
        E = (1 << (nl + nr)) - 1
        for i in T:
            E &= elig[i]
        return any(E & ~m == 0 for m in masks)

    rays_c = [np.array([to_c(x) for x in a]) for a in rays]
    rays_c = [v / np.linalg.norm(v) for v in rays_c]
    return cert, rays, rays_c, words, weights, separated


def det3(a, b, c):
    cr = icb.bil_cross(b, c)
    return icb.ad(icb.ad(icb.ml(a[0], cr[0]), icb.ml(a[1], cr[1])), icb.ml(a[2], cr[2]))


def pattern_subspaces(T, words, rays, rays_c):
    """distinct allowed subspaces (orthonormal bases, 3 x d) over all patterns"""
    subs = {}
    for pat in itertools.product(*[words[i] for i in T]):
        R = sorted(set(pat))
        if len(R) >= 3:
            # chosen rays span C^3 unless all lie in a common plane
            dep = True
            for a, b, c in itertools.combinations(R, 3):
                if det3(rays[a], rays[b], rays[c]) != icb.Z0:
                    dep = False
                    break
            if not dep:
                continue
        A = np.array([rays_c[r].conj() for r in R])          # rows a^+ ; null space = complement
        _, s, vh = np.linalg.svd(A)
        rank = int(np.sum(s > 1e-9))
        N = vh[rank:].conj().T                                 # 3 x (3 - rank)
        if N.shape[1] == 0:
            continue
        P = N @ N.conj().T
        key = tuple(np.round(P, 8).flatten().tolist())
        key = tuple((round(z.real, 7), round(z.imag, 7)) for z in np.round(P, 7).flatten())
        subs[key] = N
    return list(subs.values())


def residual(G, subs):
    expr = 0
    cons = []
    for N in subs:
        d = N.shape[1]
        if d == 1:
            c = cp.Variable(nonneg=True)
            expr = expr + c * np.outer(N[:, 0], N[:, 0].conj())
        else:
            X = cp.Variable((d, d), hermitian=True)
            cons.append(X >> 0)
            expr = expr + N @ X @ N.conj().T
    s = cp.Variable()
    if isinstance(expr, int):
        return float(np.linalg.norm(G))
    cons.append(cp.norm(expr - G, 'fro') <= s)
    prob = cp.Problem(cp.Minimize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    return float(s.value)


def random_point(rng, rad):
    H = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    H = (H + H.conj().T) / 2
    H -= np.trace(H).real / 3 * np.eye(3)
    H *= rad / np.linalg.norm(H)                     # ||3G - I||_F = rad
    return (np.eye(3) + H) / 3


def main():
    cert_path = sys.argv[1]
    out_path = sys.argv[2]
    max_triples = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    t0 = time.time()
    cert, rays, rays_c, words, weights, separated = setup(cert_path)
    rn2, rd2 = cert['radius_squared']
    r = (rn2 / rd2) ** 0.5
    n = len(words)
    rng = np.random.default_rng(12345)
    pts = [('I/3', np.eye(3) / 3)] + [('0.8r#%d' % k, random_point(rng, 0.8 * r)) for k in range(3)] + \
          [('0.5r#%d' % k, random_point(rng, 0.5 * r)) for k in range(2)]
    pairs = list(itertools.combinations(range(n), 2))
    sep_pairs = [T for T in pairs if separated(T)]
    unsep_pairs = [T for T in pairs if not separated(T)]
    min_sep_triples = [T for T in itertools.combinations(range(n), 3)
                       if separated(T) and all(not separated(S) for S in itertools.combinations(T, 2))]
    rng2 = np.random.default_rng(7)
    if len(min_sep_triples) > max_triples:
        sel = rng2.choice(len(min_sep_triples), size=max_triples, replace=False)
        trip_sample = [min_sep_triples[i] for i in sorted(sel)]
    else:
        trip_sample = min_sep_triples
    res = {'cert': cert_path, 'radius': r, 'words': n, 'pairs': len(pairs), 'separated_pairs': len(sep_pairs),
           'unseparated_pairs': len(unsep_pairs), 'minimal_separated_triples': len(min_sep_triples),
           'triples_tested': len(trip_sample), 'points': {}}
    subs_cache = {}
    for name, G in pts:
        viol = []
        min_sep_res = np.inf
        unsep_feasible = 0
        unsep_res = []
        for T in pairs + trip_sample:
            if len(T) == 3 and name not in ('I/3', '0.8r#0'):
                continue
            if T not in subs_cache:
                subs_cache[T] = pattern_subspaces(T, words, rays, rays_c)
            s = residual(G, subs_cache[T])
            if separated(T):
                min_sep_res = min(min_sep_res, s)
                if s < 1e-6:
                    viol.append([list(T), s])
            else:
                unsep_res.append(s)
                if s < 1e-6:
                    unsep_feasible += 1
        res['points'][name] = {'dist': float(np.linalg.norm(3 * G - np.eye(3))),
                               'violations_separated_but_feasible': viol,
                               'min_residual_over_separated_sets': min_sep_res,
                               'unseparated_sets_tested': len(unsep_res),
                               'unseparated_sets_feasible(res<1e-6)': unsep_feasible,
                               'time': round(time.time() - t0, 1)}
        print(json.dumps({name: res['points'][name]}), flush=True)
        json.dump(res, open(out_path, 'w'), indent=1)
    res['time'] = round(time.time() - t0, 1)
    json.dump(res, open(out_path, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'points'}))


if __name__ == '__main__':
    main()
