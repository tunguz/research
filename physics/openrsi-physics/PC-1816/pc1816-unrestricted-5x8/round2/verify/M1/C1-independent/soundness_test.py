#!/usr/bin/env python3
"""Exact soundness test of CNF clauses on structured realizations (verifier for claim M1/C1).

Generates exact rational (real) realizations of the steered-basis geometry: K symmetric positive
definite, each Alice setting a K-orthogonal basis; rays are drawn from a pool closed under K-powers
and cross products, so coincidences across settings, pole relations, K-power proportionalities,
eigenvectors and orthogonalities occur often.  For each realization every variable gets its
semantic truth value (exact arithmetic) and every clause of the tested sections is evaluated.
A violated clause would show that the CNF removes a realizable configuration (unsound).

Usage: soundness_test.py <cnf.gz> <varmap.json.gz> <sections.json|mine> <P> <N> <seed> <out.json>
For the track's CNF the per-word coverage clauses and the lex section are skipped (they are not
geometric facts); base-section aux variables (groups, served, sc, z, c, d) are given their
semantic/definitional values.  For my CNF the 'cover' clauses and the lex part are skipped.
"""
import gzip
import itertools
import json
import random
import sys
from fractions import Fraction as Fr
from math import gcd

L = 3


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mv(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def inv3(A):
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    assert det != 0
    adj = [[e * i - f * h, c * h - b * i, b * f - c * e],
           [f * g - d * i, a * i - c * g, c * d - a * f],
           [d * h - e * g, b * g - a * h, a * e - b * d]]
    return [[Fr(adj[r][s]) / det for s in range(3)] for r in range(3)]


def prim(v):
    """Scale a rational vector to a primitive integer vector (same ray)."""
    v = [Fr(x) for x in v]
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    w = [int(x * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, abs(x))
    if g == 0:
        return None
    return [x // g for x in w]


def is_zero(v):
    return all(x == 0 for x in v)


def randK(rnd):
    kind = rnd.choice(['diag', 'gen', 'rep', 'id', 'rot', 'gen'])
    if kind == 'diag':
        D = [rnd.randint(1, 6) for _ in range(3)]
        return [[Fr(D[i]) if i == j else Fr(0) for j in range(3)] for i in range(3)], kind
    if kind == 'rep':
        c = rnd.randint(2, 5)
        D = [1, 1, c]
        rnd.shuffle(D)
        return [[Fr(D[i]) if i == j else Fr(0) for j in range(3)] for i in range(3)], kind
    if kind == 'id':
        return [[Fr(int(i == j)) for j in range(3)] for i in range(3)], kind
    if kind == 'rot':
        Q = [[Fr(3, 5), Fr(4, 5), Fr(0)], [Fr(-4, 5), Fr(3, 5), Fr(0)], [Fr(0), Fr(0), Fr(1)]]
        perm = list(range(3))
        rnd.shuffle(perm)
        Q = [Q[p] for p in perm]
        D = [rnd.randint(1, 5) for _ in range(3)]
        Dm = [[Fr(D[i]) if i == j else Fr(0) for j in range(3)] for i in range(3)]
        Qt = [[Q[j][i] for j in range(3)] for i in range(3)]
        return mm(mm(Qt, Dm), Q), kind
    M = [[rnd.randint(-2, 2) for _ in range(3)] for _ in range(3)]
    Mt = [[M[j][i] for j in range(3)] for i in range(3)]
    A = mm(Mt, M)
    return [[Fr(A[i][j] + (1 if i == j else 0)) for j in range(3)] for i in range(3)], 'gen'


def realization(rnd, P):
    K, kind = randK(rnd)
    Ki = inv3(K)
    Kp = {0: [[Fr(int(i == j)) for j in range(3)] for i in range(3)]}
    for m in range(1, L + 3):
        Kp[m] = mm(Kp[m - 1], K)
        Kp[-m] = mm(Kp[-(m - 1)], Ki)
    pool = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    for _ in range(rnd.randint(1, 3)):
        v = [rnd.randint(-2, 2) for _ in range(3)]
        if not is_zero(v):
            pool.append(v)

    def cands():
        out = []
        base = pool[-8:] if len(pool) > 8 else pool
        for v in base:
            for n in (-2, -1, 0, 1, 2):
                out.append(prim(mv(Kp[n], v)))
        for u, v in itertools.combinations(base, 2):
            c = cross(u, v)
            if not is_zero(c):
                for n in (-1, 0, 1):
                    out.append(prim(mv(Kp[n], c)))
        return [c for c in out if c is not None]
    settings = []
    for x in range(P):
        for _attempt in range(50):
            C = cands()
            X0 = rnd.choice(C)
            KX0 = mv(K, X0)
            orth = [c for c in C if dot(KX0, c) == 0 and not is_zero(cross(c, X0))]
            if orth and rnd.random() < 0.75:
                X1 = rnd.choice(orth)
            else:
                v = rnd.choice(C)
                den = dot(X0, KX0)
                X1 = prim([v[i] - Fr(dot(X0, mv(K, v))) / den * X0[i] for i in range(3)])
                if X1 is None:
                    continue
            X2 = prim(mv(Ki, cross(X0, X1)))
            if X2 is None:
                continue
            B = [X0, X1, X2]
            rnd.shuffle(B)
            settings.append(B)
            pool.extend(B)
            break
        else:
            raise RuntimeError('no setting')
    # sanity: K-orthogonality within settings
    for B in settings:
        for i, j in itertools.combinations(range(3), 2):
            assert dot(B[i], mv(K, B[j])) == 0
    return K, Kp, settings, kind


def semantics(Kp, settings):
    P = len(settings)
    V = [(x, i) for x in range(P) for i in range(3)]
    vec = {(x, i): settings[x][i] for x, i in V}
    Kv = {(v, m): mv(Kp[m], vec[v]) for v in V for m in range(-L - 2, L + 3)}
    Rv = {}
    Pv = {}
    for a, b in itertools.permutations(V, 2):
        for m in range(-L - 2, L + 3):
            Rv[(a, b, m)] = dot(vec[a], Kv[(b, m)]) == 0
            Pv[(a, b, m)] = is_zero(cross(vec[a], Kv[(b, m)]))
    Ev = {a: is_zero(cross(vec[a], Kv[(a, 1)])) for a in V}
    return V, Rv, Pv, Ev


def tup(v):
    return tuple(v) if isinstance(v, list) else v


def main():
    cnf_path, vm_path, sec_arg, P, N, seed, out = sys.argv[1:8]
    P, N, seed = int(P), int(N), int(seed)
    clauses = []
    with gzip.open(cnf_path, 'rt') as f:
        for line in f:
            if line.startswith(('c', 'p')):
                continue
            lits = [int(t) for t in line.split()]
            assert lits[-1] == 0
            clauses.append(lits[:-1])
    vm = json.load(gzip.open(vm_path, 'rt'))
    mine = sec_arg.startswith('mine')
    if mine and ':' in sec_arg:
        # mine:<n_semantic>: only the first n_semantic clauses are model/closure/cover clauses;
        # the rest are lex-leader clauses (not geometric facts) and are skipped
        nsem = int(sec_arg.split(':')[1])
        clauses = clauses[:nsem]
    if mine:
        keys = {int(k): eval(v) for k, v in vm.items()}
        sec_of = None
    else:
        keys = {}
        for k, v in vm.items():
            keys[int(k)] = v
        secs = json.load(open(sec_arg))
        sec_of = []
        for name, cnt in secs:
            sec_of.extend([name] * cnt)
        assert len(sec_of) == len(clauses), (len(sec_of), len(clauses))

    def norm(key):
        """Normalize a key (list from JSON or tuple) to nested tuples."""
        if isinstance(key, (list, tuple)):
            return tuple(norm(k) for k in key)
        return key
    keys = {k: norm(v) for k, v in keys.items()}
    rnd = random.Random(seed)
    stats = {}
    failures = []
    skipped = {}
    for it in range(N):
        K, Kp, settings, kind = realization(rnd, P)
        V, Rv, Pv, Ev = semantics(Kp, settings)

        def R(a, b, m):
            return Rv[(a, b, m)]

        # their base aux: groups available, served, sc, z, c, d
        tri = lambda T: all(R(u, v, 0) for u, v in itertools.combinations(T, 2))

        def val(key):
            tag = key[0]
            if tag in ('R',):
                return R(key[1], key[2], key[3])
            if tag == 'e':
                return R(key[1], key[2], 0)
            if tag == 'P':
                return Pv[(key[1], key[2], key[3])]
            if tag == 'E':
                return Ev[key[1]]
            if tag == 'I':
                return any(R(key[1], key[2], r) for r in range(-L, L + 1))
            if tag == 'H':
                a, m, b, c, j = key[1:]
                return R(a, b, m) and R(a, c, m + j)
            if tag == 'g1':
                return True
            if tag == 'g2':
                return R(key[1], key[2], 0)
            if tag == 'g3':
                return tri(key[1:])
            if tag in ('s', 'sc'):
                return True
            if tag == 'z':
                return Pv[(key[1], key[2], 0)]
            if tag == 'c':
                t, u = key[1], key[2]
                word = [(x, t[x]) for x in range(P)]
                return any(R(u, w, 0) for w in word if w != u)
            if tag == 'd':
                t, T = key[1], key[2:]
                if len(T) == 1:
                    T = T[0]
                word = [(x, t[x]) for x in range(P)]
                return tri(T) and all(any(R(q, w, 0) for w in word if w[0] != q[0]) for q in T)
            if tag == 't':      # mine (definitional one-way aux): False always satisfies tdef
                return False
            raise KeyError(key)
        truth = {}
        for ci, cl in enumerate(clauses):
            sec = sec_of[ci] if sec_of else None
            if sec == 'lex':
                continue
            ok = False
            unknown = False
            for l in cl:
                v = abs(l)
                if v not in keys:
                    unknown = True
                    break
                if v not in truth:
                    try:
                        truth[v] = val(keys[v])
                    except KeyError:
                        truth[v] = None
                tv = truth[v]
                if tv is None:
                    unknown = True
                    break
                if (l > 0) == tv:
                    ok = True
            if unknown:
                skipped[sec or 'mine'] = skipped.get(sec or 'mine', 0) + 1
                continue
            # coverage clauses (all-positive clause over c/d (theirs) or R/t (mine, cover section)) are
            # not geometric facts; skip them
            if all(l > 0 for l in cl) and all(keys[abs(l)][0] in ('c', 'd', 't') for l in cl):
                skipped['coverage'] = skipped.get('coverage', 0) + 1
                continue
            if mine and len(cl) >= 2 and all(l > 0 for l in cl) and all(keys[abs(l)][0] in ('R', 't') for l in cl) \
                    and any(keys[abs(l)][0] == 't' for l in cl):
                skipped['coverage'] = skipped.get('coverage', 0) + 1
                continue
            name = sec or 'mine'
            st = stats.setdefault(name, [0, 0])
            st[0] += 1
            # 'exercised': all negative literals' premises true (clause decided by its positive part)
            if all(truth[abs(l)] for l in cl if l < 0) and any(l < 0 for l in cl):
                st[1] += 1
            if not ok:
                if len(failures) < 50:
                    failures.append({'iter': it, 'section': name, 'clause': [[l, keys[abs(l)]] for l in cl],
                                     'K': [[str(x) for x in r] for r in K], 'settings': settings, 'Kkind': kind})
        if it % 10 == 0:
            print(it, kind, 'failures so far', len(failures), flush=True)
    res = {'cnf': cnf_path, 'N': N, 'seed': seed, 'P': P, 'stats_[evaluated,exercised]': stats,
           'skipped': skipped, 'n_failures': len(failures), 'failures': failures}
    json.dump(res, open(out, 'w'), indent=1, default=str)
    print('done; failures', len(failures), 'stats', stats, 'skipped', skipped)


if __name__ == '__main__':
    main()
