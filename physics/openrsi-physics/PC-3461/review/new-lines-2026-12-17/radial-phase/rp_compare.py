"""Radial phase study: the other two phases along the same rays (FLOATING POINT).

For every level file (centre c, f = 1/2) this compares, on the same samples, Theta (frame 1) with
  * I     the phase of UNIFORM_SHOT.md (7) (angle compared at the cut r = -32), and
  * I_mid Experiment 1's exit-section phase (UNIFORM_SHOT phase for shots that reach the cut before the
          exit section),
  * Theta in frame 0 (frozen conformal frame at s_m) and ThetaR (raw (u, v) angles).
Reported per level: the fraction of rays on which the phase decreases between consecutive samples at a level
above its centre value (beyond the dip), and for I the plateau share: the fraction of samples whose fractional
part lies within 0.02 of its value at the centre.
Output: OUT/rp_compare.txt
Run:    python3 rp_compare.py SCRATCH OUT
"""
import glob
import math
import pathlib
import sys

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1])
OUT = pathlib.Path(sys.argv[2])
fs = sorted(glob.glob(str(SCRATCH / 'data' / 'rays_K*_c_f0.50.npz')), key=lambda s: float(s.split('_K')[1].split('_')[0]))
lines = []
for f in fs:
    d = np.load(f, allow_pickle=True)
    K = float(d['K'])
    rows = d['rows']
    res = {}
    for name, col in [('Theta', 2), ('I', 6), ('I_mid', 8), ('Theta_frame0', 15), ('ThetaR', 7)]:
        nbad = 0
        for i in range(rows.shape[0]):
            rw = rows[i]
            rw = rw[np.isfinite(rw[:, 0]) & (rw[:, 11] == -1) & (rw[:, 12] == 1)]
            t = rw[:, col]
            tc = t[0]
            dt = np.diff(t)
            if np.any((dt < -1e-9) & (t[:-1] > tc + 0.02) & (rw[:-1, 0] > 0.01)):
                nbad += 1
        res[name] = nbad/rows.shape[0]
    # plateau share of I
    allI = []
    for i in range(rows.shape[0]):
        rw = rows[i]
        rw = rw[np.isfinite(rw[:, 0]) & (rw[:, 11] == -1) & (rw[:, 12] == 1)]
        fr0 = rw[0, 6] % 1
        allI += list(np.abs(((rw[:, 6] % 1) - fr0 + 0.5) % 1 - 0.5) < 0.02)
    lines.append('K=%-12.10g decreasing rays: Theta %.3f  I %.3f  I_mid %.3f  Theta(frame 0) %.3f  ThetaR %.3f ;  '
                 'share of samples on the plateau of I: %.3f'
                 % (K, res['Theta'], res['I'], res['I_mid'], res['Theta_frame0'], res['ThetaR'], np.mean(allI)))
    print(lines[-1], flush=True)
with open(OUT / 'rp_compare.txt', 'w') as fo:
    fo.write('# Fraction of rays (of 420) on which each phase decreases between consecutive samples, at levels more than\n'
             '# 0.02 above its value at the centre and r/R > 0.01 (the dip excluded); f = 1/2. FLOATING POINT.\n')
    fo.write('\n'.join(lines) + '\n')
