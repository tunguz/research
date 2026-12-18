"""4D check of the reduction mu = -2 rot: winding of det(X + iY)^2 for the reconstructed loop of tangent planes
(kappa > 1 half from local differences, the other half by the reversal Psi), at levels where the phase is
resolved by the 360-ray sampling (small slope-ratio range). FLOATING POINT.

Run:  python ms_maslov4d.py DATA_DIR K:n [K:n ...]
"""
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_frames import maslov_winding, omega  # noqa: E402
from ms_chart import surface_points  # noqa: E402


def main():
    d = pathlib.Path(sys.argv[1])
    print('# K n | points | log kappa range | 4D winding of det(X+iY)^2 (largest phase step, rad) | '
          'Lagrangian residual median/max | expected -2 (even), 0 (odd)')
    for spec in sys.argv[2:]:
        Ks, n = spec.split(':'); n = int(n)
        P = surface_points([d/('ms_K%s_n%d.npz' % (Ks, n))])
        o = np.lexsort((P[:, 2], P[:, 1])); Q = P[o]
        e1, e2 = Q[:, 3:7], Q[:, 7:11]
        sc = (np.abs(e1[:, 0]*e2[:, 2]) + np.abs(e1[:, 2]*e2[:, 0]) + np.abs(e1[:, 1]*e2[:, 3])
              + np.abs(e1[:, 3]*e2[:, 1]))
        lag = np.abs(omega(e1, e2))/sc
        mu, jmp = maslov_winding(list(zip(e1, e2)))
        print('K=%-6s n=%d | %4d | [%.2f, %.2f] | %+.3f (%.2f) | %.1e/%.1e | %+d'
              % (Ks, n, len(Q), Q[:, 13].min(), Q[:, 13].max(), mu, jmp, np.median(lag), lag.max(),
                 -2 if n % 2 == 0 else 0))


if __name__ == '__main__':
    main()
