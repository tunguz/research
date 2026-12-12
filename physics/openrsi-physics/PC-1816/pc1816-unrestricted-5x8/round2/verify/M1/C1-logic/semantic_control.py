#!/usr/bin/env python3
"""Adversarial positive control for claim M1/C1 (written by the C1-logic verifier; shares no code with track M1).

Idea: every non-lex, non-coverage clause of the proved CNF must be satisfied by the semantic assignment
of EVERY geometric configuration (K Hermitian positive definite, each Alice setting a K-orthogonal basis).
We build many exact rational configurations that are rich in coincident rays, cross-setting
orthogonalities, eigenvectors of K and pole relations (vector pools closed under K^{+-1}, Euclidean and
K-perpendiculars), compute the semantic value of every named variable exactly (Fractions), and test
every clause.  A violated clause would be an invalid clause (a concrete error in the encoding).

Semantics used (scale invariant, so bases need not be normalised):
  e(u,v) = R(u,v,0); R(a,b,m): a^T K^m b == 0; P(a,b,k): a parallel to K^k b; E(a): K a parallel to a;
  I(b,c) = OR_{|r|<=3} R(b,c,r); H(a,m,b,c,j) = R(a,b,m) and R(a,c,m+j);
  all Bob groups chosen (B >= number of groups): g1 = 1, g2(u,v) = e(u,v), g3(T) = AND e on T;
  s(u) = 1, sc(u) = 1, z(u,v) = P(u,v,0);
  c(t,u) = OR_{w in t, w != u} e(u,w);  d(t,T) = g3(T) and AND_{q in T} OR_{w in t, w[0] != q[0]} e(q,w).
Coverage clauses (all-positive c/d clauses) and lex clauses are not semantically valid for every
configuration and are skipped (coverage is the 'game' condition; lex holds for the lex-least relabelling).

Also counts, per section, how often a clause was 'tight' (all literals but one false), i.e. actually
exercised, so the strength of the control can be judged.

usage: semantic_control.py NAME [NCONF] [SEED]
"""
import gzip
import itertools
import json
import random
import sys
from fractions import Fraction as Fr


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


# ---------------------------------------------------------------- exact linear algebra (real rationals)
def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat_vec(A, v):
    return tuple(sum(A[i][k] * v[k] for k in range(3)) for i in range(3))


def mat_inv(A):
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    assert det != 0
    adj = [[e * i - f * h, c * h - b * i, b * f - c * e],
           [f * g - d * i, a * i - c * g, c * d - a * f],
           [d * h - e * g, b * g - a * h, a * e - b * d]]
    return [[Fr(adj[r][s]) / det for s in range(3)] for r in range(3)]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def iszero(v):
    return all(x == 0 for x in v)


def canon(v):
    """canonical representative of the line through v (first nonzero entry 1)."""
    for x in v:
        if x != 0:
            return tuple(Fr(y) / x for y in v)
    raise ValueError('zero vector')


def parallel(a, b):
    return iszero(cross(a, b))


def is_pd(K):
    # Sylvester
    m1 = K[0][0]
    m2 = K[0][0] * K[1][1] - K[0][1] * K[1][0]
    a, b, c = K[0]
    d, e, f = K[1]
    g, h, i = K[2]
    m3 = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    return m1 > 0 and m2 > 0 and m3 > 0


# ---------------------------------------------------------------- configuration generator
def random_K(rng, kind):
    if kind == 'I':
        return [[Fr(int(i == j)) for j in range(3)] for i in range(3)]
    if kind == 'diag':
        ds = rng.sample([1, 2, 3, 4, 5, 9], 3)
        if rng.random() < 0.3:
            ds[1] = ds[0]           # degenerate eigenvalue
        return [[Fr(ds[i] if i == j else 0) for j in range(3)] for i in range(3)]
    while True:
        M = [[Fr(rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)]
        K = mat_mul([[M[j][i] for j in range(3)] for i in range(3)], M)
        for i in range(3):
            K[i][i] += rng.randint(0, 2)
        if is_pd(K):
            return K


def build_config(rng, P, Kkind):
    K = random_K(rng, Kkind)
    Ki = mat_inv(K)
    seeds = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1), (1, -1, 2),
             (1, 2, 0), (2, -1, 1)]
    pool = {}
    for s in rng.sample(seeds, rng.randint(3, 7)):
        v = canon(tuple(Fr(x) for x in s))
        pool[v] = v
    ops = 0
    while len(pool) < rng.randint(15, 45) and ops < 400:
        ops += 1
        vs = list(pool)
        a, b = rng.choice(vs), rng.choice(vs)
        r = rng.random()
        if r < 0.3:
            w = cross(a, b)                       # Euclidean perpendicular of a, b
        elif r < 0.6:
            w = mat_vec(Ki, cross(a, b))          # K-perpendicular of a, b
        elif r < 0.8:
            w = mat_vec(K, a)
        else:
            w = mat_vec(Ki, a)
        if iszero(w):
            continue
        w = canon(w)
        pool[w] = w
    vs = list(pool)
    settings = []
    used = []
    for x in range(P):
        for _try in range(200):
            # bias: v1 shared with / orthogonal to an earlier setting's vector
            r = rng.random()
            if used and r < 0.35:
                v1 = rng.choice(used)                                 # coincident ray
            elif used and r < 0.7:
                u = rng.choice(used)
                cand = [v for v in vs if dot(v, u) == 0]
                v1 = rng.choice(cand) if cand else rng.choice(vs)     # orthogonal to an earlier ray
            else:
                v1 = rng.choice(vs)
            cand2 = [v for v in vs + used if dot(v1, mat_vec(K, v)) == 0 and not parallel(v, v1)]
            if cand2 and rng.random() < 0.8:
                v2 = rng.choice(cand2)
            else:
                w = rng.choice(vs + used)
                v2 = mat_vec(Ki, cross(v1, w))
                if iszero(v2):
                    continue
                v2 = canon(v2)
            v3 = mat_vec(Ki, cross(v1, v2))
            if iszero(v3):
                continue
            v3 = canon(v3)
            B = [v1, v2, v3]
            assert dot(B[0], mat_vec(K, B[1])) == 0 and dot(B[0], mat_vec(K, B[2])) == 0 and \
                dot(B[1], mat_vec(K, B[2])) == 0
            rng.shuffle(B)
            settings.append(B)
            used += B
            break
        else:
            return None
    return K, settings


# ---------------------------------------------------------------- semantic assignment
def semantic(vm_items, K, X, P):
    Kp = {0: [[Fr(int(i == j)) for j in range(3)] for i in range(3)]}
    Ki = mat_inv(K)
    for m in range(1, 4):
        Kp[m] = mat_mul(Kp[m - 1], K)
        Kp[-m] = mat_mul(Kp[-m + 1], Ki)
    vec = lambda w: X[w[0]][w[1]]
    cacheR, cacheP = {}, {}

    def R(a, b, m):
        key = (a, b, m) if a < b else (b, a, m)
        if key not in cacheR:
            cacheR[key] = dot(vec(a), mat_vec(Kp[m], vec(b))) == 0
        return cacheR[key]

    def Pp(a, b, k):
        key = (a, b, k)
        if key not in cacheP:
            cacheP[key] = parallel(vec(a), mat_vec(Kp[k], vec(b)))
        return cacheP[key]

    def E(a):
        return parallel(vec(a), mat_vec(K, vec(a)))

    def e(u, v):
        return R(u, v, 0)

    val = {}
    for i, o in vm_items:
        k = o[0]
        if not isinstance(k, str):
            continue                      # lex auxiliary
        if k == 'e':
            val[i] = e(o[1], o[2])
        elif k == 'R':
            val[i] = R(o[1], o[2], o[3])
        elif k == 'P':
            val[i] = Pp(o[1], o[2], o[3])
        elif k == 'E':
            val[i] = E(o[1])
        elif k == 'I':
            val[i] = any(R(o[1], o[2], r) for r in range(-3, 4))
        elif k == 'H':
            a, m, b, c, j = o[1:]
            val[i] = R(a, b, m) and R(a, c, m + j)
        elif k == 'g1':
            val[i] = True
        elif k == 'g2':
            val[i] = e(o[1], o[2])
        elif k == 'g3':
            T = o[1:]
            val[i] = all(e(u, v) for u, v in itertools.combinations(T, 2))
        elif k in ('s', 'sc'):
            val[i] = True
        elif k == 'z':
            val[i] = Pp(o[1], o[2], 0)
        elif k == 'c':
            t, u = o[1], o[2]
            word = [(x, t[x]) for x in range(P)]
            val[i] = any(e(u, w) for w in word if w != u)
        elif k == 'd':
            t, T = o[1], o[2]
            word = [(x, t[x]) for x in range(P)]
            val[i] = all(e(q, w) for q, w in itertools.combinations(T, 2)) and \
                all(any(e(q, w) for w in word if w[0] != q[0]) for q in T)
        else:
            raise ValueError(o)
    return val


def main():
    name = sys.argv[1]
    nconf = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed)
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(name + '.varmap.json.gz', 'rt')).items()}
    sections = json.load(open(name + '.sections.json'))
    clauses = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(x)
    P = max(o[1][0] for o in vm.values() if isinstance(o[0], str) and o[0] == 'g1') + 1
    # tag clauses
    tagged = []
    pos = 0
    for sname, n in sections:
        for cl in clauses[pos:pos + n]:
            if sname == 'lex':
                continue
            kinds = {vm[abs(l)][0] if isinstance(vm[abs(l)][0], str) else 'lexaux' for l in cl}
            if sname == 'base' and kinds <= {'c', 'd'} and all(l > 0 for l in cl):
                tag = 'coverage'
            else:
                tag = sname
            tagged.append((tag, cl))
        pos += n
    ncov = sum(1 for t, _ in tagged if t == 'coverage')
    print(f'P={P}; clauses {len(clauses)}; tested (non-lex, non-coverage) {len(tagged) - ncov}; coverage {ncov}',
          flush=True)
    vm_items = list(vm.items())
    viol = {}
    tight = {}
    examples = []
    stats = {'configs': 0, 'by_K': {}, 'max_edges': 0, 'max_coinc': 0, 'max_covered_words': 0,
             'configs_with_eigvec_nontrivialK': 0}
    kinds_cycle = ['I', 'diag', 'gen', 'gen', 'diag']
    k = 0
    while stats['configs'] < nconf:
        Kkind = kinds_cycle[k % len(kinds_cycle)]
        k += 1
        cfg = build_config(rng, P, Kkind)
        if cfg is None:
            continue
        K, X = cfg
        val = semantic(vm_items, K, X, P)
        stats['configs'] += 1
        stats['by_K'][Kkind] = stats['by_K'].get(Kkind, 0) + 1
        ne = sum(1 for i, o in vm_items if isinstance(o[0], str) and o[0] == 'e' and val[i])
        nco = sum(1 for i, o in vm_items if isinstance(o[0], str) and o[0] == 'P' and o[3] == 0
                  and o[1][0] != o[2][0] and val[i])
        stats['max_edges'] = max(stats['max_edges'], ne)
        stats['max_coinc'] = max(stats['max_coinc'], nco)
        covered = 0
        for tag, cl in tagged:
            sat = [(l > 0) == val[abs(l)] for l in cl]
            if tag == 'coverage':
                covered += any(sat)
                continue
            nt = sum(sat)
            if nt == 0:
                viol[tag] = viol.get(tag, 0) + 1
                if len(examples) < 10:
                    examples.append({'section': tag, 'clause': [[('+' if l > 0 else '-'), vm[abs(l)]] for l in cl],
                                     'K': [[str(x) for x in row] for row in K],
                                     'X': [[[str(c) for c in v] for v in B] for B in X]})
            elif nt == 1:
                # tight: exactly one literal true; count it as exercised if that literal is a positive one
                # whose truth is forced (all negative literals are false => premises true)
                if all((l > 0) for l, s in zip(cl, sat) if s):
                    tight[tag] = tight.get(tag, 0) + 1
        stats['max_covered_words'] = max(stats['max_covered_words'], covered)
        if stats['configs'] % 10 == 0:
            print(f"configs {stats['configs']}: violations {viol}; edges max {stats['max_edges']}, "
                  f"cross coincidences max {stats['max_coinc']}", flush=True)
    out = {'name': name, 'P': P, 'seed': seed, 'stats': stats, 'violations': viol,
           'premises_true_conclusion_forced_counts': tight, 'examples': examples}
    print(json.dumps({k: v for k, v in out.items() if k != 'examples'}, default=str))
    if examples:
        print('EXAMPLE VIOLATION', json.dumps(examples[0], default=str))
    print('NO CLAUSE VIOLATED' if not viol else 'CLAUSE VIOLATIONS FOUND')
    return out


if __name__ == '__main__':
    o = main()
    if len(sys.argv) > 4:
        json.dump(o, open(sys.argv[4], 'w'), indent=1, default=str)
