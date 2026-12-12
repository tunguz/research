#!/usr/bin/env python3
"""Exact soundness controls: planted realizations over the Gaussian integers.

Each configuration has a Hermitian positive definite K with Gaussian-integer
entries and, per setting, three nonzero pairwise K-orthogonal vectors with
Gaussian-integer entries, built with Hermitian cross products.  All
Hermitian-orthogonal pairs are found exactly and given as input edges
(same-setting pairs included when they occur).  Both closures (mine and
Astra's unmodified deduction code) are run in both modes, and EVERY derived
fact is tested exactly in the realization:
  O(a,b,m): v_a^* K^m v_b == 0,   P(a,b,k): v_a parallel to K^k v_b.
Negative powers use adj(K) (K^-1 = adj(K)/det K, det K > 0), which changes
neither zero tests nor proportionality.
A sound rule system must derive no false fact and no contradiction
(in distinct mode: unless two rays of different settings coincide).

usage: planted.py SEED_START N_CONFIGS OUT.json
"""
import json
import random
import sys
from math import gcd
from mpc_closure import closure, fact_set
from astra_patched import load, astra_facts

L = 4


def gm(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def ga(x, y):
    return (x[0] + y[0], x[1] + y[1])


def gs(x, y):
    return (x[0] - y[0], x[1] - y[1])


def gc(x):
    return (x[0], -x[1])


Z = (0, 0)


def hdot(u, v):
    s = Z
    for i in range(3):
        s = ga(s, gm(gc(u[i]), v[i]))
    return s


def cross(u, v):
    return [gs(gm(u[1], v[2]), gm(u[2], v[1])),
            gs(gm(u[2], v[0]), gm(u[0], v[2])),
            gs(gm(u[0], v[1]), gm(u[1], v[0]))]


def hperp(u, v):
    return reduce_vec([gc(x) for x in cross(u, v)])


def iszero(v):
    return all(x == Z for x in v)


def parallel(u, v):
    return iszero(cross(u, v))


def reduce_vec(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x[0]))
        g = gcd(g, abs(x[1]))
    if g > 1:
        v = [(x[0] // g, x[1] // g) for x in v]
    return v


def matvec(M, v):
    return [ga(ga(gm(M[i][0], v[0]), gm(M[i][1], v[1])), gm(M[i][2], v[2])) for i in range(3)]


def matmul(A, B):
    return [[ga(ga(gm(A[i][0], B[0][j]), gm(A[i][1], B[1][j])), gm(A[i][2], B[2][j])) for j in range(3)]
            for i in range(3)]


def adj(M):
    # adjugate: transpose of cofactor matrix
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            r = [k for k in range(3) if k != i]
            c = [k for k in range(3) if k != j]
            minor = gs(gm(M[r[0]][c[0]], M[r[1]][c[1]]), gm(M[r[0]][c[1]], M[r[1]][c[0]]))
            if (i + j) % 2:
                minor = (-minor[0], -minor[1])
            C[i][j] = minor
    return [[C[j][i] for j in range(3)] for i in range(3)]


def make_K(rng, kind):
    I = [[(1, 0) if i == j else Z for j in range(3)] for i in range(3)]
    if kind == 'identity':
        return I
    if kind == 'diag':
        d = [rng.choice([1, 2, 3, 4, 5]) for _ in range(3)]
        return [[(d[i], 0) if i == j else Z for j in range(3)] for i in range(3)]
    if kind == 'diag_distinct':
        d = rng.sample([1, 2, 3, 4, 5, 7], 3)
        return [[(d[i], 0) if i == j else Z for j in range(3)] for i in range(3)]
    real = (kind == 'real')
    M = [[(rng.randint(-2, 2), 0 if real else rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)]
    Mh = [[gc(M[j][i]) for j in range(3)] for i in range(3)]
    K = matmul(Mh, M)
    c = rng.choice([1, 2])
    for i in range(3):
        K[i][i] = ga(K[i][i], (c, 0))
    return K


def rand_vec(rng, real, lo=-2, hi=2):
    while True:
        v = [(rng.randint(lo, hi), 0 if real else rng.randint(lo, hi)) for _ in range(3)]
        if not iszero(v):
            return reduce_vec(v)


def build(seed):
    rng = random.Random(seed)
    kind = rng.choice(['identity', 'diag', 'diag_distinct', 'real', 'complex', 'complex'])
    real = kind in ('identity', 'diag', 'diag_distinct', 'real') and rng.random() < 0.6
    K = make_K(rng, kind)
    P = rng.randint(3, 7)
    allow_coincide = rng.random() < 0.3
    eig = [[(1, 0), Z, Z], [Z, (1, 0), Z], [Z, Z, (1, 0)]] if kind.startswith('diag') or kind == 'identity' else []
    settings = []
    pool = []
    tries = 0
    while len(settings) < P and tries < 2000:
        tries += 1
        t = rng.random()
        try:
            if not settings or t < 0.08:
                v0 = rand_vec(rng, real)
                v1 = hperp(matvec(K, v0), rand_vec(rng, real))
            elif eig and t < 0.16:
                # eigenbasis setting, or a setting containing one eigenvector
                if rng.random() < 0.5:
                    trip = [e[:] for e in eig]
                    rng.shuffle(trip)
                    v0, v1 = trip[0], trip[1]
                else:
                    v0 = rng.choice(eig)
                    v1 = hperp(matvec(K, v0), rng.choice(pool))
            elif allow_coincide and t < 0.3:
                v0 = rng.choice(pool)
                v1 = hperp(matvec(K, v0), rng.choice(pool))
            elif t < 0.6:
                x, y, z = rng.sample(pool, 3) if len(pool) >= 3 else (pool + pool + pool)[:3]
                v0 = hperp(x, y)
                v1 = hperp(matvec(K, v0), z)
            elif t < 0.85:
                z1, z2, x = rng.sample(pool, 3) if len(pool) >= 3 else (pool + pool + pool)[:3]
                v1 = hperp(z1, z2)
                v0 = hperp(x, matvec(K, v1))
            else:
                # v0 orthogonal to x, y; v1 chosen so that v2 is orthogonal to w
                x, y, w = rng.sample(pool, 3) if len(pool) >= 3 else (pool + pool + pool)[:3]
                v0 = hperp(x, y)
                if iszero(v0):
                    continue
                Ka = adj(K)
                Kinv_w = matvec(Ka, w)          # proportional to K^-1 w (positive factor)
                # v1 = (v0^* K v0) Kinv_w - (v0^* Kinv_w') v0 with the same positive scaling
                # K-orthogonality: v0^* K v1 = (v0^*Kv0)(v0^* K Kinv_w) - (v0^* K Kinv_w)(v0^*Kv0) = 0
                a = hdot(v0, matvec(K, v0))
                bcoef = hdot(v0, matvec(K, Kinv_w))
                v1 = [gs(gm(a, Kinv_w[i]), gm(bcoef, v0[i])) for i in range(3)]
                v1 = reduce_vec(v1)
            if iszero(v0) or iszero(v1):
                continue
            v0 = reduce_vec(v0)
            v1 = reduce_vec(v1)
            v2 = hperp(matvec(K, v0), matvec(K, v1))
            if iszero(v2):
                continue
            trip = [v0, v1, v2]
            # exact K-orthogonality inside the setting
            ok = all(hdot(trip[i], matvec(K, trip[j])) == Z for i in range(3) for j in range(3) if i != j)
            if not ok:
                continue
            # no repeated ray inside a setting (automatic) ; across settings only if allowed
            if not allow_coincide:
                if any(parallel(u, v) for u in trip for v in pool):
                    continue
            settings.append(trip)
            pool.extend(trip)
        except ValueError:
            continue
    return K, settings, kind, real, allow_coincide


def verify_config(seed, find_obstruction):
    K, settings, kind, real, allow_coincide = build(seed)
    P = len(settings)
    verts = [(x, i) for x in range(P) for i in range(3)]
    vec = {(x, i): settings[x][i] for x in range(P) for i in range(3)}
    edges = []
    for s in range(len(verts)):
        for t in range(s + 1, len(verts)):
            a, b = verts[s], verts[t]
            if hdot(vec[a], vec[b]) == Z:
                edges.append([list(a), list(b)])
    coincident = any(parallel(vec[verts[s]], vec[verts[t]])
                     for s in range(len(verts)) for t in range(s + 1, len(verts))
                     if verts[s][0] != verts[t][0])
    Ka = adj(K)
    powvec = {}
    for v in verts:
        w = vec[v]
        powvec[(v, 0)] = w
        cur = w
        for e in range(1, L + 1):
            cur = reduce_vec(matvec(K, cur))
            powvec[(v, e)] = cur
        cur = w
        for e in range(1, L + 1):
            cur = reduce_vec(matvec(Ka, cur))
            powvec[(v, -e)] = cur

    def true_fact(f):
        kind_, a, b, e = f
        if kind_ == 'O':
            return hdot(vec[a], powvec[(b, e)]) == Z
        return parallel(vec[a], powvec[(b, e)])

    rec = {'seed': seed, 'Kkind': kind, 'real': real, 'P': P, 'n_edges': len(edges),
           'coincident_rays': coincident}
    for distinct in (True, False):
        tag = 'distinct' if distinct else 'coincident'
        r = closure(P, edges, L=L, distinct=distinct, stop_early=True)
        mine = fact_set(r)
        conflict, af = astra_facts(find_obstruction, P, edges, L, distinct)
        false_mine = [f for f in mine if not true_fact(f)]
        false_astra = [f for f in af if not true_fact(f)]
        stats = {
            'my_contradiction': bool(r['contradictions']),
            'astra_contradiction': conflict is not None,
            'n_facts': len(af),
            'false_facts_mine': len(false_mine),
            'false_facts_astra': len(false_astra),
            'facts_equal': mine == af,
            'nontrivial_O': sum(1 for f in af if f[0] == 'O' and f[3] not in (0, 1)),
            'nontrivial_P': sum(1 for f in af if f[0] == 'P' and not (f[1] == f[2] and f[3] == 0)),
            'P_shift_nonzero': sum(1 for f in af if f[0] == 'P' and f[3] != 0),
            'rules_used': {},
        }
        for f, why in r['just'].items():
            rule = why[0]
            if rule == 'X':
                rule = 'X_j0_distinct' if why[-1] == ('DISTINCT_J0',) else (
                    'X_j%d' % ((why[2][3] - why[1][3])))
                rule = rule if rule in ('X_j0_distinct', 'X_j0') else 'X_jnonzero'
            stats['rules_used'][rule] = stats['rules_used'].get(rule, 0) + 1
        if false_mine or false_astra:
            stats['example_false'] = [list(map(str, f)) for f in (false_mine + false_astra)[:5]]
        rec[tag] = stats
    return rec


if __name__ == '__main__':
    start, n, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    fo = load()
    recs = []
    for seed in range(start, start + n):
        rec = verify_config(seed, fo)
        recs.append(rec)
        bad = []
        for tag in ('distinct', 'coincident'):
            s = rec[tag]
            if s['false_facts_mine'] or s['false_facts_astra'] or not s['facts_equal']:
                bad.append(tag + ':facts')
            if s['my_contradiction'] or s['astra_contradiction']:
                if tag == 'coincident' or not rec['coincident_rays']:
                    bad.append(tag + ':CONTRADICTION_ON_REALIZABLE')
        if bad:
            print('SEED', seed, 'PROBLEM', bad, json.dumps(rec)[:2000], flush=True)
        if (seed - start) % 25 == 0:
            json.dump(recs, open(outp, 'w'))
            print('progress', seed, flush=True)
    json.dump(recs, open(outp, 'w'))
    print('done', len(recs), flush=True)
