#!/usr/bin/env python3
"""Independent orbit check for E57 six-subsets: build the monomial group
(permutation x diagonal 6th-root phases x optional conjugation) directly,
induce permutations of the 22 bases, count orbits of 6-subsets by Burnside,
and check that the track's 331 representatives are pairwise inequivalent
with orbit sizes summing to C(22,6)."""
import itertools, json, sys
from math import comb
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS
LS.init('e57')
rays, bases = LS.RAYS, LS.BASES
print('rays', len(rays), 'bases', len(bases))
# completeness of the basis list: all orthogonal triples
n = len(rays)
M = np.abs(np.array(rays).conj() @ np.array(rays).T)
cnt = sum(1 for i, j, k in itertools.combinations(range(n), 3) if M[i, j] < 1e-9 and M[i, k] < 1e-9 and M[j, k] < 1e-9)
print('orthogonal triples', cnt)
def find(v):
    for i, r in enumerate(rays):
        if abs(abs(np.vdot(r, v)) - 1) < 1e-9:
            return i
    return None
z = np.exp(2j * np.pi / 6)
perms = set()
for P in itertools.permutations(range(3)):
    for ph in itertools.product(range(6), repeat=3):
        for cj in (0, 1):
            D = np.array([z ** p for p in ph])
            rp = []
            for v in rays:
                w = np.conj(v) if cj else v
                rp.append(find(D * w[list(P)]))
            assert None not in rp
            bp = tuple(bases.index(tuple(sorted(rp[i] for i in B))) for B in bases)
            perms.add(bp)
perms = sorted(perms)
print('distinct induced basis permutations', len(perms))
# Burnside on 6-subsets
def cycles(p):
    seen = [False] * len(p); out = []
    for i in range(len(p)):
        if not seen[i]:
            L = 0; j = i
            while not seen[j]:
                seen[j] = True; j = p[j]; L += 1
            out.append(L)
    return out
def fixed_k_subsets(cyc, k):
    # number of ways to choose cycles with total length k
    dp = [0] * (k + 1); dp[0] = 1
    for L in cyc:
        for t in range(k, L - 1, -1):
            dp[t] += dp[t - L]
    return dp[k]
tot = sum(fixed_k_subsets(cycles(p), 6) for p in perms)
print('Burnside orbits of 6-subsets', tot / len(perms))
R = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results/e57_six_reps.json'))['reps']
P = np.array(perms)
canon = {}
size_sum = 0
for r in R:
    imgs = set(tuple(sorted(P[g, list(r)])) for g in range(len(P)))
    size_sum += len(imgs)
    c = min(imgs)
    canon.setdefault(c, []).append(tuple(r))
print('reps', len(R), 'distinct canonical forms', len(canon), 'orbit size sum', size_sum, 'C(22,6)', comb(22, 6))
