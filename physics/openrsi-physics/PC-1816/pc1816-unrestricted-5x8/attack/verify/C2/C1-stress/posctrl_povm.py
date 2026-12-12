#!/usr/bin/env python3
"""Positive control for the track's POVM oracle (povm_check.Cone.feasible,
Clarabel) on GENUINELY non-projective POVMs: the two eight-outcome POVMs of
the followup's real analogue of Cabello's configuration (5 real Alice bases,
G = I).  For each POVM we compute the exact set T of Alice words it excludes
(integer arithmetic), the eligible generator set E_T, and ask the track's
oracle whether I is in cone(E_T).  Expected: True for both (they are POVMs).
Also: the robust dual margin (should be ~0, i.e. no separating H), and the
fractional POVM cover from the track's column generation run to convergence
with the track's original oracle: must be <= 11 (an 11-setting game exists)."""
import json, sys, itertools, time
import numpy as np
from fractions import Fraction as F
import warnings; warnings.filterwarnings('ignore')
import robust_oracle as RO
from common import Config, PC
import cgx

d = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/followup/real-analogue-game.json'))
alice_int = [[e['vector'] for e in B] for B in d['alice']]
alice = [[np.array(v, dtype=complex) for v in B] for B in alice_int]
C = Config(alice)
cone = PC.Cone(C, None)
words = C.words
print('words', len(words), 'special lines', cone.nl, 'generators', len(cone.masks))
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
for y in (9, 10):
    bob = [e['vector'] for e in d['bob'][y]]
    # exact completeness check of the POVM: sum weight * v v^T == I
    S = [[F(0)] * 3 for _ in range(3)]
    for e in d['bob'][y]:
        wgt = F(e['weight'][0], e['weight'][1]); v = e['vector']
        for i in range(3):
            for j in range(3):
                S[i][j] += wgt * v[i] * v[j]
    complete = all(S[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3))
    T = [k for k, w in enumerate(words)
         if all(any(dot(alice_int[x][w[x]], b) == 0 for x in range(len(w))) for b in bob)]
    Tm = sum(1 << k for k in T)
    E = 0
    for g, m in enumerate(cone.masks):
        if (m & Tm) == Tm:
            E |= 1 << g
    ok = RO._orig(cone, E)
    margin = RO.dual_margin(cone, E)
    print('Bob setting', y, 'POVM exact-complete', complete, '|T| =', len(T), 'eligible generators', bin(E).count('1'),
          'track oracle feasible:', ok, 'dual margin %.3g' % margin, flush=True)
# convergence of the track's column generation with the ORIGINAL oracle
t = time.time()
res, cols, cone2, C2 = cgx.column_generation_x(alice, node_limit=400_000, time_limit=500, stop_lb=None)
print('real analogue fractional POVM cover (track CG, original oracle):', res['lb'], res['lp_upper'], res['status'],
      res['iters'], '%.0fs' % (time.time() - t), flush=True)
# projective-only fractional bound for comparison
from common import maximal_masks, lp_cover_bound
ms = C.candidate_masks(include_free=True)
print('projective conservative LP cover', lp_cover_bound(maximal_masks(list(ms)), len(words)))
