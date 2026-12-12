#!/usr/bin/env python3
"""Independent recount of the complex seed classes: 3x3 unitaries whose columns
lie in R^3/sqrt(k) (R = Z[omega] or Z[i]), 2 <= k <= KMAX, non-monomial, up to
left/right monomial unitaries (any phases) and complex conjugation.
Classes are identified by an exact invariant: |z_ij|^2 and all 2x2 Bargmann
products z_ik z_jl conj(z_il) conj(z_jk) (exact ring arithmetic, complete for
the supports a 3x3 unitary can have), minimised over row/column permutations
and conjugation.  Different k representing the same class are merged after
scaling invariants to a common denominator (rational comparison).
Then the families' seeds (seeds_eis21.json / seeds_gauss26.json) are mapped."""
import sys, json, itertools
from fractions import Fraction as Fr
import numpy as np
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/'
fam = sys.argv[1]; KMAX = int(sys.argv[2])
if fam == 'eis':
    # a + b w, w^2 = -1 - w
    def mul(x, y):
        a, b = x; c, d = y
        return (a * c - b * d, a * d + b * c - b * d)
    def conj(x):
        a, b = x
        return (a - b, -b)
    def norm(x):
        a, b = x
        return a * a - a * b + b * b
    L = int(2 * KMAX ** 0.5) + 2
    units = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)]
    def to_c(x):
        return x[0] + x[1] * np.exp(2j * np.pi / 3)
else:
    def mul(x, y):
        a, b = x; c, d = y
        return (a * c - b * d, a * d + b * c)
    def conj(x):
        return (x[0], -x[1])
    def norm(x):
        return x[0] * x[0] + x[1] * x[1]
    L = int(KMAX ** 0.5) + 1
    units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    def to_c(x):
        return x[0] + 1j * x[1]
elems = [(a, b) for a in range(-L, L + 1) for b in range(-L, L + 1) if norm((a, b)) <= KMAX]
bynorm = {}
for e in elems:
    bynorm.setdefault(norm(e), []).append(e)
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def inner(u, v):          # sum conj(u_i) v_i
    s = (0, 0)
    for a, b in zip(u, v):
        s = add(s, mul(conj(a), b))
    return s
def ray_canon(v):
    best = None
    for u in units:
        w = tuple(mul(u, x) for x in v)
        if best is None or w < best:
            best = w
    return best
classes = {}
for k in range(2, KMAX + 1):
    vecs = set()
    for n1 in bynorm:
        for n2 in bynorm:
            n3 = k - n1 - n2
            if n3 not in bynorm:
                continue
            for z1 in bynorm[n1]:
                for z2 in bynorm[n2]:
                    for z3 in bynorm[n3]:
                        vecs.add(ray_canon((z1, z2, z3)))
    vecs = sorted(vecs)
    n = len(vecs)
    orth = [[inner(vecs[i], vecs[j]) == (0, 0) for j in range(n)] for i in range(n)]
    cnt = 0
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for l in range(j + 1, n):
                if not (orth[i][l] and orth[j][l]):
                    continue
                Z = [vecs[i], vecs[j], vecs[l]]          # columns
                M = [[Z[c][r] for c in range(3)] for r in range(3)]   # M[r][c]
                if all(sum(1 for c in range(3) if M[r][c] != (0, 0)) == 1 for r in range(3)):
                    continue                           # monomial
                cnt += 1
                best = None
                for cj in (False, True):
                    M0 = [[conj(x) if cj else x for x in row] for row in M]
                    for p in itertools.permutations(range(3)):
                        for q in itertools.permutations(range(3)):
                            V = [[M0[p[r]][q[c]] for c in range(3)] for r in range(3)]
                            A = tuple(Fr(norm(V[r][c]), k) for r in range(3) for c in range(3))
                            Bs = []
                            for (r1, r2) in itertools.combinations(range(3), 2):
                                for (c1, c2) in itertools.combinations(range(3), 2):
                                    b = mul(mul(V[r1][c1], V[r2][c2]), mul(conj(V[r1][c2]), conj(V[r2][c1])))
                                    bc = to_c(b) / (k * k)
                                    Bs.append((round(bc.real, 9) + 0.0, round(bc.imag, 9) + 0.0))
                            key = (A, tuple(Bs))
                            if best is None or key < best:
                                best = key
                classes.setdefault(best, k)
    print(fam, 'k', k, 'rays', n, 'non-monomial bases', cnt, 'classes so far', len(classes), flush=True)
print('TOTAL classes', len(classes))
seeds = json.load(open(FAM + ('seeds_eis21.json' if fam == 'eis' else 'seeds_gauss26.json')))
print('families seeds', len(seeds))


# ---- map the families' seeds (float matrices) onto the exact classes
def float_key(U):
    best = None
    for cj in (False, True):
        V0 = np.conj(U) if cj else U
        for p in itertools.permutations(range(3)):
            for q in itertools.permutations(range(3)):
                V = V0[np.ix_(p, q)]
                A = tuple(Fr(abs(V[r, c]) ** 2).limit_denominator(2000) for r in range(3) for c in range(3))
                Bs = []
                for (r1, r2) in itertools.combinations(range(3), 2):
                    for (c1, c2) in itertools.combinations(range(3), 2):
                        b = V[r1, c1] * V[r2, c2] * np.conj(V[r1, c2]) * np.conj(V[r2, c1])
                        Bs.append((round(b.real, 9) + 0.0, round(b.imag, 9) + 0.0))
                key = (A, tuple(Bs))
                if best is None or key < best:
                    best = key
    return best


from collections import Counter
hits = Counter(); miss = []
for s in seeds:
    U = np.array([[complex(*z) for z in row] for row in s['matrix']])
    kk = float_key(U)
    if kk in classes:
        hits[kk] += 1
    else:
        miss.append(s.get('k'))
print('families seeds mapped to exact classes:', sum(hits.values()), 'distinct classes hit', len(hits),
      'classes hit more than once', sum(1 for v in hits.values() if v > 1), 'seeds not matching any class', len(miss), miss,
      'exact classes not hit', len(set(classes) - set(hits)))
dups = [(classes[k_], v) for k_, v in hits.items() if v > 1]
print('duplicate classes (k of first appearance, multiplicity):', dups)
