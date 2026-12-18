"""K-dependence of the corner V1 in face coordinates (floating point).

It at fixed face points (log p, log D) near A_dbl, shot with log g = log(K/2) - log p - log D, for K from
1e-9 down to 1e-80. In the face chart K enters only through the small jet g and through m_+(K).
Run: python sk_facecheck.py > facecheck.txt
"""
import math
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C  # noqa: E402

PTS = [(-1.6, -0.6), (-1.45, -0.66), (-2.0, -1.0), (-1.0, -1.2), (-1.39, -0.70)]
print('face points (log p, log D): %s' % PTS)
print('K, then It at each point (side in brackets: -1 return, +1 escape)')
for K in (1e-9, 1e-12, 1e-20, 1e-30, 1e-50, 1e-80):
    vals = []
    for lp, lD in PTS:
        o = C.shot(math.log(K/2) - lp - lD, lp, K, want=2)
        vals.append('%.9f(%+d)' % (o[3], int(o[0])))
    print('%.0e  %s' % (K, '  '.join(vals)))
