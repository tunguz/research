#!/usr/bin/env python3
"""Map the pinned Cabello control game (pc1816-agent-kit/projective/control-game.json,
read as data) onto this folder's 22-basis list. Entry encodings: int n -> n;
[[a,0],[0,b]] -> a + i sqrt(3) b.  Physical vectors as given (state = identity
coefficient matrix, P ~ |alpha^T beta|^2), so they map directly to the bilinear
convention used by stress_check.py.  Usage: python -B cabello_map.py DIR"""
import json, sys
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import stress_check as SC
game = json.load(open(HERE.parents[4] / 'pc1816-agent-kit' / 'projective' / 'control-game.json'))
def val(z):
    if isinstance(z, int):
        return complex(z)
    (a, r0), (i0, b) = z
    assert r0 == 0 and i0 == 0
    return complex(a, b * 3 ** 0.5)
rays, bases, NZ = SC.build_library()
zz = np.exp(1j * np.pi / 3)
C = [np.array([0 if c is None else zz ** c for c in r]) for r in rays]
def ray_index(v):
    v = np.array(v); v = v / np.linalg.norm(v)
    js = [j for j, u in enumerate(C) if abs(abs(np.vdot(u / np.linalg.norm(u), v)) - 1) < 1e-9]
    assert len(js) == 1, js
    return js[0]
bidx = {frozenset(t): k for k, t in enumerate(bases)}
out = {}
for side in ('alice', 'bob'):
    idx = []
    for base in game[side]:
        rs = frozenset(ray_index([val(z) for z in e['vector']]) for e in base)
        idx.append(bidx[rs])
    out[side] = idx
rep = json.load(open(Path(sys.argv[1]) / 'stress_results.json'))
out['matches_one_of_the_three_5x9_covers'] = any(sorted(out['alice']) == r['alice'] and sorted(out['bob']) == r['example_cover_9']
                                                  for r in rep['cover_enumeration'] if len(r['alice']) == 5 and r.get('covers_of_size_9'))
print(json.dumps(out))
