"""Fine local grid of a phase in (alpha, u = -log10(1 - r/R)) around a point; PL critical points, gradient.
FLOATING POINT.  Run: python cv_zoom.py PHASE K x y DALPHA DU NA NU OUT.npz"""
import math, pathlib, sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_morse as MO, cv_phase as P   # noqa: E402


def col(args):
    ph, K, a, us, R0 = args
    lev = P.Level(K)
    R = lev.R(a, r_pt=0.0, r_guess=R0, rel=10**(-us.max() - 3))
    e = np.array([math.cos(a), math.sin(a)])
    return R, [P.value(ph, K, lev.A(lev.Xc + (1 - 10**(-u))*R*e)) for u in us]


def main():
    ph, K = sys.argv[1], float(sys.argv[2]); X0 = np.array([float(sys.argv[3]), float(sys.argv[4])])
    DA, DU, NA, NU = float(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]); OUT = sys.argv[9]
    lev = P.Level(K)
    a0, r0 = lev.polar(X0)
    R0 = lev.R(a0, r_pt=r0, rel=1e-3)
    u0 = -math.log10(1 - r0/R0)
    angs = a0 + np.linspace(-DA, DA, NA); us = u0 + np.linspace(-DU, DU, NU)
    with Pool(2) as pool:
        res = pool.map(col, [(ph, K, a, us, R0) for a in angs])
    R = np.array([r[0] for r in res]); F = np.array([r[1] for r in res])
    np.savez(OUT, K=K, ph=ph, angs=angs, us=us, R=R, F=F, u0=u0, a0=a0)
    Fa = np.gradient(F, angs, axis=0); Fu = np.gradient(F, us, axis=1)
    print('u0=%.3f a0=%.6f  F in [%.4f, %.4f]' % (u0, a0, np.nanmin(F), np.nanmax(F)))
    print('dF/du in [%.3g, %.3g]   dF/dalpha in [%.3g, %.3g]' % (np.nanmin(Fu), np.nanmax(Fu), np.nanmin(Fa), np.nanmax(Fa)))
    # rows: where dF/dalpha changes sign along alpha (angular extrema), and dF/du there
    for j in range(0, NU, max(1, NU//12)):
        s = np.sign(Fa[:, j]); idx = np.where(s[:-1] != s[1:])[0]
        print('u=%.3f  angular extrema at alpha-a0 = %s  with dF/du = %s  F = %s' % (us[j], [round(angs[i]-a0, 6) for i in idx],
              [round(Fu[i, j], 3) for i in idx], [round(F[i, j], 4) for i in idx]))
    # PL classification on the interior (treat as rays: rows = alpha, columns = u)
    Fp, hole = MO.prepare(F); crit, _ = MO.classify(Fp, -1e9)
    crit = [c for c in crit if 1 <= c['i'] <= NA-2 and 1 <= c['k'] <= NU-3]
    print('PL interior critical points:', [(c['type'], round(c['val'], 4), round(angs[c['i']]-a0, 6), round(us[c['k']], 3)) for c in crit])


if __name__ == '__main__':
    main()
