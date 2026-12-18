"""Are the ray reversals next to A_dbl critical points of the phase?  FLOATING POINT.

For each (phase, K, ray angle) of a reversal reported by the radial-phase study (rp_dbl_f*.txt):
  1. sample the phase on the ray at NU1 points in u = -log10(1 - r/R) in [U0, U1] and locate the local
     maxima/minima along the ray (the reversal);
  2. on a 2-D grid (angle a +- DA, u +- DU around the reversal, NA x NU points) compute the winding number of the
     finite-difference gradient around every cell (cv_index.py) and the PL critical points (cv_morse.py), and
     the angular derivative at the reversal points.  A cell with nonzero index marks a critical point.

Run: python cv_reversal.py OUT.txt  (the list of reversals is in REVERSALS below)
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_index as IX   # noqa: E402
import cv_morse as MO   # noqa: E402
import cv_phase as P    # noqa: E402

REVERSALS = [('th60', 1e-4, -2.656540), ('th60', 1e-3, -2.703771), ('th60', 0.005, -2.699659),
             ('th60', 0.01, -2.723805), ('th60', 0.015, -2.744215), ('th60', 0.03, -2.809241),
             ('th50', 0.005, -2.699500), ('th50', 0.01, -2.723165)]
U0, U1, NU1 = 2.0, 6.0, 1601
DA, DU, NA, NU = 3e-3, 0.25, 121, 81


def column(args):
    ph, K, a, us, Rg = args
    lev = P.Level(K)
    R = lev.R(a, r_pt=0.0, r_guess=Rg, rel=10**(-us.max() - 3))
    e = np.array([math.cos(a), math.sin(a)])
    return R, [P.value(ph, K, lev.A(lev.Xc + (1 - 10**(-u))*R*e)) for u in us]


def main():
    out = open(sys.argv[1], 'w')
    def say(s):
        print(s, flush=True)
        out.write(s + '\n')
    say('# reversals next to A_dbl: 1-D location on the ray, then a 2-D gradient-index test. FLOATING POINT.')
    say('# grid: angle a0 +- %.0e rad (scaled frame), u = -log10(1-r/R) in u_rev +- %.2f, %dx%d' % (DA, DU, NA, NU))
    with Pool(2) as pool:
        for ph, K, a0 in REVERSALS:
            a0 = a0 % (2*math.pi)
            us1 = np.linspace(U0, U1, NU1)
            R0, f1 = column((ph, K, a0, us1, None))
            f1 = np.array(f1)
            df = np.diff(f1)
            ext = [i for i in range(1, len(df)) if np.isfinite(df[i]) and np.isfinite(df[i - 1]) and df[i]*df[i - 1] < 0]
            if not ext:
                say('%s K=%g a=%.6f: no reversal at this resolution (NU1=%d)' % (ph, K, a0, NU1))
                continue
            urev = us1[ext]
            say('%s K=%g a=%.6f: ray extrema at u = %s, Theta = %s' % (ph, K, a0, np.round(urev, 4).tolist(),
                                                                       np.round(f1[ext], 4).tolist()))
            uc = float(np.mean(urev))
            angs = a0 + np.linspace(-DA, DA, NA)
            us = uc + np.linspace(-DU, DU, NU)
            res = pool.map(column, [(ph, K, a, us, R0) for a in angs], chunksize=4)
            F = np.array([r[1] for r in res])
            idx, Fa, Fu = IX.cell_index(F, angs - a0, us)
            nz = np.argwhere(idx != 0)
            Fp, hole = MO.prepare(F)
            crit, _ = MO.classify(Fp, -1e9)
            crit = [c for c in crit if 1 <= c['i'] <= NA - 2 and 1 <= c['k'] <= NU - 3]
            # angular derivative where the ray derivative vanishes (folds): sign changes of Fu along u
            fold_fa = []
            for i in range(NA):
                s = np.sign(Fu[i])
                for j in np.where(s[:-1]*s[1:] < 0)[0]:
                    fold_fa.append(Fa[i, j])
            fold_fa = np.array(fold_fa)
            nrev = sum(1 for i in range(NA) if np.any(np.diff(F[i]) < 0))
            np.savez_compressed(pathlib.Path(sys.argv[1]).with_suffix('') .as_posix() + '_%s_K%g.npz' % (ph, K),
                                F=F, angs=angs, us=us, a0=a0)
            say('   2-D: Theta in [%.4f, %.4f]; rays (of %d) with a decrease: %d; fold points %d with dTheta/da in '
                '[%.3g, %.3g] (all one sign: %s); cells with nonzero gradient index: %d; PL interior critical points: %s'
                % (np.nanmin(F), np.nanmax(F), NA, nrev, len(fold_fa),
                   fold_fa.min() if len(fold_fa) else np.nan, fold_fa.max() if len(fold_fa) else np.nan,
                   bool(len(fold_fa)) and bool(np.all(fold_fa > 0) or np.all(fold_fa < 0)), len(nz),
                   [(c['type'], round(c['val'], 4)) for c in crit]))
    out.close()


if __name__ == '__main__':
    main()
