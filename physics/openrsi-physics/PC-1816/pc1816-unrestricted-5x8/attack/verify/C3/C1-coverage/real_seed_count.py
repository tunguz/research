#!/usr/bin/env python3
"""Independent exact count of real rational orthogonal 3x3 matrices with
denominator 1 < d <= DMAX, up to left/right signed permutation matrices and
overall sign (the equivalence used for the S5 family).  Integer arithmetic.
All rotations with denominator d come from primitive quaternions of norm
d, 2d or 4d, so quaternions up to norm 4*DMAX are enumerated.  Then the 224
seeds of seeds_real120.json are mapped to the classes."""
import json, sys, itertools
import numpy as np
from math import gcd
sys.dont_write_bytecode = True
DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 119
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/'
L = int((4 * DMAX) ** 0.5) + 1
r = np.arange(-L, L + 1)
A, B, C, D = np.meshgrid(r, r, r, r, indexing='ij')
A, B, C, D = A.ravel(), B.ravel(), C.ravel(), D.ravel()
N = A * A + B * B + C * C + D * D
keep = (N > 0) & (N <= 4 * DMAX)
A, B, C, D, N = A[keep], B[keep], C[keep], D[keep], N[keep]
M = np.stack([A*A+B*B-C*C-D*D, 2*(B*C-A*D), 2*(B*D+A*C),
              2*(B*C+A*D), A*A-B*B+C*C-D*D, 2*(C*D-A*B),
              2*(B*D-A*C), 2*(C*D+A*B), A*A-B*B-C*C+D*D], axis=1).astype(np.int64)
g = np.gcd.reduce(np.abs(M), axis=1)
g = np.gcd(g, N)        # entries/g and N/g: reduce fraction M/N
Mr = M // g[:, None]; d = N // g
# further reduce: gcd of all entries with d
g2 = np.gcd(np.gcd.reduce(np.abs(Mr), axis=1), d)
Mr = Mr // g2[:, None]; d = d // g2
sel = (d > 1) & (d <= DMAX)
Mr, d = Mr[sel], d[sel]
print('quaternions', len(N), 'rotations kept (with multiplicity)', len(d))


def canon(m9):
    m = list(m9)
    for x in m:
        if x != 0:
            if x < 0:
                m = [-y for y in m]
            break
    return tuple(m)


def det3(m):
    a, b, c, d_, e, f, g_, h, i = m
    return a*(e*i-f*h) - b*(d_*i-f*g_) + c*(d_*h-e*g_)


elems = {}
for row, dd in zip(Mr.tolist(), d.tolist()):
    k = (dd, canon(row))
    elems[k] = 1
keys = list(elems)
print('distinct rotations up to sign', len(keys))
idx = {k: i for i, k in enumerate(keys)}
P12 = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]]); P123 = np.array([[0, 1, 0], [0, 0, 1], [1, 0, 0]]); S1 = np.diag([-1, 1, 1])
gens = [P12, P123, S1]
par = list(range(len(keys)))


def find(x):
    while par[x] != x:
        par[x] = par[par[x]]; x = par[x]
    return x


for i, (dd, m) in enumerate(keys):
    Mm = np.array(m).reshape(3, 3)
    for G in gens:
        for img in (G @ Mm, Mm @ G):
            v = img.ravel().tolist()
            if det3(v) < 0:
                v = [-x for x in v]
            j = idx[(dd, canon(v))]
            a, b = find(i), find(j)
            if a != b:
                par[a] = b
roots = {}
for i in range(len(keys)):
    roots.setdefault(find(i), []).append(i)
print('classes (seeds) with 1 < d <=', DMAX, ':', len(roots))
from collections import Counter
cnt = Counter(keys[v[0]][0] for v in roots.values())
print('by denominator', sorted(cnt.items()))
# map families' seeds
seeds = json.load(open(FAM + 'seeds_real120.json'))
hit = Counter()
bad = 0
for s in seeds:
    Mi = np.array(s['int_matrix']); dd = s['n']
    v = Mi.ravel().tolist()
    if det3(v) < 0:
        v = [-x for x in v]
    k = (dd, canon(v))
    if k not in idx:
        bad += 1; continue
    hit[find(idx[k])] += 1
print('families seeds', len(seeds), 'not found', bad, 'classes hit', len(hit), 'hit twice+', sum(1 for v in hit.values() if v > 1),
      'classes missed', len(set(roots) - set(hit)))
missed = sorted(set(roots) - set(hit), key=lambda r_: keys[r_][0])
for r_ in missed[:20]:
    print(' missed class rep', keys[r_])
