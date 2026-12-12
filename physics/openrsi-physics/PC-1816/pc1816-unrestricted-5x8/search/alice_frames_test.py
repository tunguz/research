#!/usr/bin/env python3
"""Limited test of non-projective Alice settings: Cabello's five bases with one
basis replaced by (a) every positive four-outcome rank-one POVM whose rays are
among Cabello's 69 special lines, (b) the nine-outcome Hesse SIC POVM.
Bob: projective, continuous orientations (conservative lower bound)."""
import itertools, sys, os, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evaluator import Config, normalize
from cover import milp_min_cover, lp_cover_bound

w = np.exp(2j * np.pi / 3)
F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
def flip(v, k):
    v = v.copy(); v[k] = -v[k]; return v
CAB = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]

def four_frames(lines):
    out = []
    P = [np.outer(v, v.conj()) for v in lines]
    for q in itertools.combinations(range(len(lines)), 4):
        A = np.array([np.concatenate([P[i].real.ravel(), P[i].imag.ravel()]) for i in q]).T
        b = np.concatenate([np.eye(3).ravel(), np.zeros(9)])
        x, res, rk, _ = np.linalg.lstsq(A, b, rcond=None)
        if rk == 4 and np.linalg.norm(A @ x - b) < 1e-9 and np.all(x > 1e-9):
            out.append([lines[i] for i in q])
    return out

def evaluate(alice):
    C = Config(alice, frames=True)
    ms = C.candidate_masks(include_free=True)
    lp = lp_cover_bound(list(ms), len(C.words))
    k = milp_min_cover(list(ms), len(C.words))[0] if lp <= 9.5 else None
    return lp, k

C0 = Config(CAB)
lines = C0.special_lines()
fr = four_frames(lines)
print('four-ray positive frames among the 69 lines:', len(fr), flush=True)
best = []
for x in range(5):
    for f in fr:
        alice = [B for i, B in enumerate(CAB) if i != x] + [f]
        lp, k = evaluate(alice)
        best.append((lp, k, x))
best.sort(key=lambda t: t[0])
print('replace one basis by a four-outcome frame: smallest LP bounds', [(round(a, 3), b, c) for a, b, c in best[:8]])
sic = [normalize(v) for v in ([0, 1, -1], [0, 1, -w], [0, 1, -w * w], [-1, 0, 1], [-w, 0, 1], [-w * w, 0, 1], [1, -1, 0], [1, -w, 0], [1, -w * w, 0])]
for x in range(5):
    alice = [B for i, B in enumerate(CAB) if i != x] + [sic]
    print('replace basis', x, 'by Hesse SIC: LP %.3f, min %s' % evaluate(alice), flush=True)
