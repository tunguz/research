#!/usr/bin/env python3
"""C6 verifier: semantic test of the closure clauses of a proved M1 CNF on explicitly constructed
realizations (independent of closure_enc.py / check_closure_cnf.py; uses only the CNF and its varmap).

A realization: K Hermitian positive definite 3x3; for every setting x a K-orthonormal basis X_{x,0..2}.
Semantics (by variable name): e(u,v) / R(a,b,m): a^* K^m b = 0;  P(a,b,k): a = lam K^k b;
E(a): K a = mu a;  I(b,c): some R(b,c,r), |r| <= 3;  H(a,m,b,c,j): R(a,b,m) and R(a,c,m+j).
Realizations are built with many forced coincidences (powers K^k of earlier vectors, vectors orthogonal
to two K-power images, eigenvectors, edges) so that clause premises actually fire.  Every closure
clause must be satisfied.  Numerical zero tests use a relative tolerance 1e-9 and realizations with
any value in the ambiguous band (1e-9, 1e-6) are discarded (logged).
usage: semantic_closure_test.py NAME(with path, no extension) NREAL SEED
"""
import gzip
import json
import sys

import numpy as np

TOL, AMB = 1e-9, 1e-6


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


def load(name):
    sections = json.load(open(name + '.sections.json'))
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(name + '.varmap.json.gz', 'rt')).items()}
    cls = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    cls.append(cur)
                    cur = []
                else:
                    cur.append(x)
    out, pos = [], 0
    for s, n in sections:
        if s.startswith('closure:'):
            out += [(s[8:], c) for c in cls[pos:pos + n]]
        pos += n
    return out, vm


def mpow(K, n):
    w, U = np.linalg.eigh(K)
    return (U * w ** n) @ U.conj().T


def rand_unitary(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z)
    return Q * (np.diag(R) / abs(np.diag(R)))


def perp(u, v):
    """vector Hermitian-orthogonal to u and v"""
    return np.conj(np.cross(u, v))


class Amb(Exception):
    pass


def realization(P, rng):
    kind = rng.choice(['generic', 'diag', 'degenerate', 'identity'], p=[0.45, 0.25, 0.2, 0.1])
    U = rand_unitary(rng) if kind != 'diag' else np.eye(3)
    if kind == 'identity':
        d = np.ones(3)
    elif kind == 'degenerate':
        a, b = rng.uniform(0.2, 5, size=2)
        d = np.array([a, a, b])
    else:
        d = rng.uniform(0.2, 5, size=3)
    K = (U * d) @ U.conj().T
    K = (K + K.conj().T) / 2
    Kp = {n: mpow(K, n) for n in range(-8, 9)}
    evecs = [U[:, i] for i in range(3)]
    X = {}
    used_pairs = []

    def knorm(v):
        nv = np.real(np.vdot(v, K @ v))
        if nv < 1e-12:
            raise Amb('degenerate vector')
        return v / np.sqrt(nv)

    def any_vertex():
        keys = list(X)
        return X[keys[rng.integers(len(keys))]] if keys else None

    for x in range(P):
        t1 = rng.choice(['rand', 'pow', 'perp2', 'eig'], p=[0.2, 0.3, 0.35, 0.15]) if X else rng.choice(['rand', 'eig'])
        if t1 == 'rand':
            f = rng.normal(size=3) + 1j * rng.normal(size=3)
        elif t1 == 'eig':
            f = evecs[rng.integers(3)] * np.exp(1j * rng.uniform(0, 6.3))
        elif t1 == 'pow':
            f = Kp[int(rng.integers(-2, 3))] @ any_vertex()
        else:
            keys = list(X)
            if used_pairs and rng.random() < 0.6:
                b, c, j = used_pairs[rng.integers(len(used_pairs))]
            else:
                i1, i2 = rng.choice(len(keys), size=2, replace=False)
                b, c = keys[i1], keys[i2]
                j = int(rng.integers(-2, 3))
                used_pairs.append((b, c, j))
            m = int(rng.integers(-2, 3))
            f = perp(Kp[m] @ X[b], Kp[m + j] @ X[c])
        f = knorm(f)
        t2 = rng.choice(['rand', 'edge', 'eig'], p=[0.3, 0.6, 0.1]) if X else 'rand'
        s = None
        if t2 == 'edge':
            c = any_vertex()
            m = int(rng.choice([0, 0, 0, -1, 1, 2, -2]))
            s = perp(K @ f, Kp[m] @ c)
        elif t2 == 'eig':
            # an eigenvector K-orthogonal to f exists only if f is in the span of the other two eigenvectors
            s = None
        if s is None or np.linalg.norm(s) < 1e-9:
            r = rng.normal(size=3) + 1j * rng.normal(size=3)
            s = r - f * np.vdot(f, K @ r)
        s = knorm(s)
        t = knorm(perp(K @ f, K @ s))
        Bx = [f, s, t]
        perm = rng.permutation(3)
        for i in range(3):
            X[(x, i)] = Bx[perm[i]] * np.exp(1j * rng.uniform(0, 6.3))
    return K, Kp, X, kind


def semantics(vm, K, Kp, X):
    cache = {}

    def zero(a, b, m):
        key = ('R', a, b, m)
        if key in cache:
            return cache[key]
        va, vb = X[a], Kp[m] @ X[b]
        val = abs(np.vdot(va, vb)) / (np.linalg.norm(va) * np.linalg.norm(vb))
        if TOL < val < AMB:
            raise Amb(f'ambiguous R {a} {b} {m}: {val:.2e}')
        cache[key] = val <= TOL
        return cache[key]

    def par(u, w):
        nu, nw = np.linalg.norm(u), np.linalg.norm(w)
        val = np.linalg.norm(np.cross(u, w)) / (nu * nw)
        if TOL < val < AMB:
            raise Amb(f'ambiguous parallel test {val:.2e}')
        return val <= TOL

    val = {}
    for i, o in vm.items():
        k = o[0]
        if k == 'e':
            val[i] = zero(o[1], o[2], 0)
        elif k == 'R':
            val[i] = zero(o[1], o[2], o[3])
        elif k == 'P':
            val[i] = par(X[o[1]], Kp[o[3]] @ X[o[2]])
        elif k == 'E':
            val[i] = par(K @ X[o[1]], X[o[1]])
        elif k == 'I':
            val[i] = any(zero(o[1], o[2], r) for r in range(-3, 4))
        elif k == 'H':
            a, m, b, c, j = o[1:]
            val[i] = zero(a, b, m) and zero(a, c, m + j)
    return val


def main():
    name, nreal, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    clauses, vm = load(name)
    P = 1 + max(o[1][0] for o in vm.values() if o[0] == 'E')
    rng = np.random.default_rng(seed)
    viol, fired, amb, done = {}, {}, 0, 0
    kinds = {}
    examples = []
    truecount = {'R': 0, 'P': 0, 'E': 0, 'e': 0, 'H': 0, 'I': 0}
    while done < nreal:
        try:
            K, Kp, X, kind = realization(P, rng)
            val = semantics(vm, K, Kp, X)
        except Amb:
            amb += 1
            continue
        done += 1
        kinds[kind] = kinds.get(kind, 0) + 1
        for i, v in val.items():
            if v:
                truecount[vm[i][0]] += 1
        for sch, c in clauses:
            sat = False
            prem = True
            for l in c:
                v = val[abs(l)]
                if (l > 0) == v:
                    sat = True
                if l < 0 and not v:
                    prem = False
            if prem and any(l < 0 for l in c):
                fired[sch] = fired.get(sch, 0) + 1
            if not sat:
                viol[sch] = viol.get(sch, 0) + 1
                if len(examples) < 10:
                    examples.append({'schema': sch, 'clause': [[l, list(vm[abs(l)])] for l in c], 'kind': kind})
    out = {'cnf': name, 'realizations': done, 'discarded_ambiguous': amb, 'by_K_kind': kinds,
           'clauses_per_realization': len(clauses), 'violations': viol, 'premise_fired_counts': fired,
           'true_semantic_values_total': truecount, 'violation_examples': examples}
    print(json.dumps(out, default=str))


if __name__ == '__main__':
    main()
