#!/usr/bin/env python3
"""Born-rule level check of the tie-break (s1 = s2 + s3, s3 > 0): tied frames -> rank-one
POVMs (Alice alpha = conj(u/sqrt s), Bob beta = u/sqrt s), tie-break selection, then
p(a,b|x,y) = <psi|A (x) B|psi> for every Alice-Bob pair.  Uses my random_games.py helpers.
Writes results/tie_born.json."""
import json, os
import numpy as np
import random_games as R
HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261210)
worst, fails, n = np.inf, 0, 0
for it in range(300):
    s2, s3 = (1.0, 1.0) if it % 5 == 0 else sorted(rng.random(2) + 1e-3, reverse=True)
    s = np.array([s2 + s3, s2, s3]); s = s / np.linalg.norm(s); s[0] = s[1] + s[2]
    nX, nY = int(rng.integers(1, 7)), int(rng.integers(1, 12))
    frames = [R.tied_orbit_frame(s, rng, n_dirs=2, phases=True) for _ in range(nX + nY)]
    # adversarial copies across parties: Bob input y copies Alice input y with partner first
    for y in range(min(nX, nY)):
        P = frames[y]
        j = int(np.argmin([R.nip(P[0], P[k]) if k else np.inf for k in range(len(P))]))
        frames[nX + y] = P[[j] + [k for k in range(len(P)) if k != j]]
    sel, kd = R.construct(frames, rng)
    assert all(k == 'tied' for k in kd)
    A = [[np.outer(a, a.conj()) for a in (U / np.sqrt(s)).conj()] for U in frames[:nX]]
    B = [[np.outer(b, b.conj()) for b in (U / np.sqrt(s))] for U in frames[nX:]]
    for P in A + B:
        assert np.allclose(sum(P), np.eye(3), atol=1e-9)
    for x in range(nX):
        for y in range(nY):
            p = R.born(s, A[x][sel[x]], B[y][sel[nX + y]])
            worst = min(worst, p)
            fails += p <= 1e-15
    n += 1
out = dict(instances=n, born_failures=int(fails), min_born=float(worst))
print(out)
json.dump(out, open(os.path.join(HERE, 'results', 'tie_born.json'), 'w'), indent=1)
