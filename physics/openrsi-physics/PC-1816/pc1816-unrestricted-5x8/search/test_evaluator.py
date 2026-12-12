#!/usr/bin/env python3
"""Sanity check: Cabello's Alice configuration must give minimum 9 projective
Bob settings, matching the kit's projective theorem."""
import sys, os, time
sys.path.insert(0, os.path.dirname(__file__))
import numpy as np
from evaluator import Config
from cover import milp_min_cover, maximal_masks, popcount

w = np.exp(2j * np.pi / 3)
F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
def flip(v, k):
    v = v.copy(); v[k] = -v[k]; return v
E = [np.eye(3)[k] for k in range(3)]
alice = [E, F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
t = time.time()
C = Config(alice)
print(C.summary())
masks = C.candidate_masks()
mm = maximal_masks(list(masks))
print('candidate masks', len(masks), 'maximal', len(mm), 'sizes', sorted({popcount(m) for m in mm}, reverse=True)[:10])
k, sol = milp_min_cover(mm, 243)
print('min projective Bob settings:', k, '%.1fs' % (time.time() - t))
