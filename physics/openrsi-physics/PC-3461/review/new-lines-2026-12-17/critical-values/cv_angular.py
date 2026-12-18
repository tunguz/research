"""Critical points in the tongue at A_dbl via angular extremum curves.  FLOATING POINT.

Coordinates: polar from c(K) in the scaled frame, (a, u) with a in a0 +- DA and r = R_fit(a) (1 - 10^-u), R_fit a
quartic fit of the distance to the stable curve over the window (a smooth chart; points outside are skipped).
At each r_j the phase is sampled in a and refined adaptively until consecutive values differ by at most
DTH (this resolves the hairpin walls, where the phase jumps by several units over 1e-5 rad); every local
extremum in a is refined by golden-section search.  A critical point of the phase lies on an angular-extremum
curve, and there d(Theta_ext)/dr = dTheta/dr (the angular derivative vanishes).  So if Theta_ext is strictly
increasing in r along every curve, the window contains no critical point (up to the r-spacing).  The output lists
every curve with the smallest increment of Theta_ext between consecutive radii, and every decrease.

Run: python cv_angular.py PHASE K a0 DA U0 U1 NU OUT.txt [procs]
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_phase as P   # noqa: E402

DTH = 0.05
AMIN = 1e-11      # no refinement below this angular spacing: steeper steps are counted as unresolved cliffs
NA0 = 201


def level(args):
    ph, K, a0, DA, u, coef = args
    lev = P.Level(K)
    r = u
    Rf = lambda a: np.polyval(coef, (a - a0)/DA)
    f = lambda a: P.value(ph, K, lev.A(lev.Xc + Rf(a)*(1 - 10**(-u))*np.array([math.cos(a), math.sin(a)])))
    A = list(a0 + np.linspace(-DA, DA, NA0))
    V = [f(a) for a in A]
    for _ in range(40):
        ins = []
        for i in range(len(A) - 1):
            if np.isfinite(V[i]) and np.isfinite(V[i + 1]) and abs(V[i + 1] - V[i]) > DTH and A[i + 1] - A[i] > AMIN:
                ins.append(i)
        if not ins:
            break
        for i in reversed(ins):
            am = 0.5*(A[i] + A[i + 1])
            A.insert(i + 1, am)
            V.insert(i + 1, f(am))
    A, V = np.array(A), np.array(V)
    dA, dV = np.diff(A), np.diff(V)
    cliffs = [(float(A[i]), float(V[i]), float(V[i + 1])) for i in range(len(dA))
              if dA[i] <= 2*AMIN and np.isfinite(dV[i]) and abs(dV[i]) > DTH]
    ext = []
    for i in range(1, len(A) - 1):
        if not (np.isfinite(V[i - 1]) and np.isfinite(V[i]) and np.isfinite(V[i + 1])):
            continue
        if min(A[i] - A[i - 1], A[i + 1] - A[i]) < 100*AMIN:
            continue
        if (V[i] - V[i - 1])*(V[i + 1] - V[i]) < 0:
            typ = 'max' if V[i] > V[i - 1] else 'min'
            lo, hi = A[i - 1], A[i + 1]
            g = (math.sqrt(5) - 1)/2
            sgn = -1 if typ == 'max' else 1
            c, d = hi - g*(hi - lo), lo + g*(hi - lo)
            fc, fd = sgn*f(c), sgn*f(d)
            for _ in range(40):
                if fc < fd:
                    hi, d, fd = d, c, fc
                    c = hi - g*(hi - lo)
                    fc = sgn*f(c)
                else:
                    lo, c, fc = c, d, fd
                    d = lo + g*(hi - lo)
                    fd = sgn*f(d)
            am = 0.5*(lo + hi)
            ext.append((typ, am, f(am)))
    return r, len(A), int(np.isfinite(V).sum()), ext, cliffs


def main():
    ph, K, a0, DA = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
    U0, U1, NU = float(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7])
    outf = sys.argv[8]
    procs = int(sys.argv[9]) if len(sys.argv) > 9 else 2
    lev = P.Level(K)
    # smooth model of the stable curve across the window: quartic fit of R(a) at 9 angles (relative 1e-14)
    ta = np.linspace(-1, 1, 9)
    Rs = [lev.R(a0 + DA*t, r_pt=0.0, rel=1e-14) for t in ta]
    coef = np.polyfit(ta, Rs, 4)
    fit_err = float(np.max(np.abs(np.polyval(coef, ta) - Rs))/Rs[4])
    us = np.linspace(U0, U1, NU)
    with Pool(procs) as pool:
        res = pool.map(level, [(ph, K, a0, DA, u, coef) for u in us], chunksize=1)
    # link extrema into curves by type and nearest angle
    curves = []
    for j, (r, na, nf, ext, cl) in enumerate(res):
        for typ, am, v in ext:
            best = None
            for c in curves:
                if c['typ'] == typ and c['j'][-1] == j - 1:
                    dd = abs(c['a'][-1] - am)
                    if best is None or dd < best[0]:
                        best = (dd, c)
            if best is not None and best[0] < 0.05*DA and best[1].get('used') != j:
                c = best[1]
                c['j'].append(j); c['a'].append(am); c['v'].append(v); c['used'] = j
            else:
                curves.append(dict(typ=typ, j=[j], a=[am], v=[v], used=j))
    lines = ['# %s K=%g: angular extremum curves in a0 +- %.1e (a0 = %.9f), u = %.2f..%.2f (%d radii), DTH = %.2f. '
             'FLOATING POINT.' % (ph, K, DA, a0, U0, U1, NU, DTH),
             '# samples per radius: %d..%d; finite: %d..%d; R(a) quartic fit residual %.1e relative' % (
                 min(r[1] for r in res), max(r[1] for r in res), min(r[2] for r in res), max(r[2] for r in res), fit_err)]
    ndec = 0
    for c in curves:
        v = np.array(c['v'])
        dv = np.diff(v)
        dec = int((dv <= 0).sum())
        ndec += dec
        lines.append('%s curve: u %.3f..%.3f (%d radii), a-a0 %+.3e..%+.3e, Theta %.4f..%.4f, min increment %s, '
                     'decreases %d%s' % (c['typ'], us[c['j'][0]], us[c['j'][-1]], len(v), min(c['a']) - a0,
                                         max(c['a']) - a0, v.min(), v.max(),
                                         ('%.4f' % dv.min()) if len(dv) else '-', dec,
                                         ('  <-- at Theta %s' % np.round(v[1:][dv <= 0], 4).tolist()) if dec else ''))
    lines.append('total decreases along curves: %d' % ndec)
    for j, rr in enumerate(res):
        if rr[4]:
            lines.append('u=%.3f: %d unresolved cliffs (steps > %.2f over <= %.0e rad), e.g. Theta %.3f -> %.3f at a-a0 %+.6e'
                         % (us[j], len(rr[4]), DTH, 2*AMIN, rr[4][0][1], rr[4][0][2], rr[4][0][0] - a0))
    open(outf, 'w').write('\n'.join(lines) + '\n')
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
