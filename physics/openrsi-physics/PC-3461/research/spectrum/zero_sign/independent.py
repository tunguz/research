"""Cross-check every grid row with real tensor harmonics and Komar integrals.

The integral profile solver and Kerr spin inverse are shared with scan.py.
These are numerical consistency tests, without rigorous error bounds.
"""
import csv
import sys
import warnings

import numpy as np
from numpy.polynomial.chebyshev import Chebyshev

from integral import HERE, match_kerr, resonance, solve
from weyl import spectrum


def check():
    x, weights = np.polynomial.legendre.leggauss(112)
    poles = np.array([-1., 1.])
    changes, ratios = [], []
    with (HERE / 'grid.csv').open() as fp:
        rows = list(csv.DictReader(fp))
    for row in rows:
        t, a = float(row['tau']), float(row['a'])
        ln, lk = float(row['new2']), float(row['kerr2'])
        # spin_jac returns the determinant in log spins divided by tau^2.
        _, k = solve(t, a, 48)
        ratios.append([solve(t, a, 48, spin_jac=True)*t*t/ln,
                       resonance(k, 48)/lk])
        drift = []
        for name, metric in zip(('new', 'kerr'), solve(t, a, 60)):
            values = spectrum(metric, degree=36, nq=115)[:3]
            saved = [float(row[name+str(i)]) for i in (1, 2, 3)]
            assert np.sign(values[1]) == np.sign(saved[1])
            drift.append(max(abs(values-saved)))

        # Integrate omega' and h(m_i) on the section without using the
        # endpoint formulas for the twist span and charge integrals.
        bg, k = solve(t, a, 62)
        g, p, b = (bg[key] for key in ('G', 'P', 'B'))
        omega = Chebyshev.interpolate(
            lambda u: np.sqrt(bg['K'])/(g(u)*p(u)**2), 144).integ(lbnd=-1.)
        rods = g(poles)*np.sqrt(p(poles))/b(poles)
        area = rods.prod()*omega(1.)/2
        integrals = (omega(x)[:, None]-omega(poles)).T @ (weights*p(x)/g(x))
        spins = np.abs(rods*area*integrals/4)
        _, ak = match_kerr(*spins, [k['m'], k['z']])
        difference = area/ak-1
        saved = float(row['area_ratio_minus_one'])
        assert np.sign(difference) == np.sign(saved)
        saved_spins = np.array([float(row['left']), float(row['right'])])
        changes.append(drift+[max(abs(spins/saved_spins-1)), abs(difference-saved)])
    peaks = np.max(changes, axis=0)
    assert np.all(peaks < [1e-9, 1e-9, 1e-10, 1e-11])
    assert np.isfinite(ratios).all() and np.min(ratios) > 0
    print(len(rows), 'rows passed all sign tests')
    print('Max |eigenvalue drift| (non-affine, Kerr), relative spin drift, '
          'absolute area-ratio drift', peaks)
    print('Jacobian / new mode and resonance / Kerr mode ranges',
          np.min(ratios, axis=0), np.max(ratios, axis=0))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    if sys.platform == 'darwin':
        warnings.filterwarnings('ignore', message='.* encountered in matmul',
                                category=RuntimeWarning)
    check()
