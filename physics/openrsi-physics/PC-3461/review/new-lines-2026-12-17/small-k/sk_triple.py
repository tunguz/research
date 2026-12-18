"""Direct check of a triple crossing of an integer level on one ray from c(K) (floating point).

The ray from c(K) through the limiting stable curve at D/p = e^kappa (as in sk_dip.py 'rays') is sampled on a
uniform grid in u = -log10(distance to the stable curve / rho_s) over [u0, u1]. For every sample it records It
(half-time phase), It_raw (same section, raw angles), I (UNIFORM_SHOT phase at the cut), the lift check and
the slope ratio. Reports every crossing of the level L by each of the three phases. At a genuine solution all
three equal L, so their crossings must coincide.
If RP_SCRATCH is set (folder holding librpshoot.so, built from the radial-phase study's rp_shoot.cpp, with
rp_lib.py next to this script), the same points are also shot with that independent code, and the crossings
of its mid-section phase Theta (f = 1/2 and f = 0.6) and of its I are reported too.
Run: python sk_triple.py K kappa u0 u1 npts L LINESREF [out.npz]
     python sk_triple.py K theta u0 u1 npts L theta [out.npz]      (ray from c(K) at the given angle)
"""
import math
import os
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C          # noqa: E402
import cx_census as CC      # noqa: E402
import sk_dip as SD         # noqa: E402


def main():
    K = float(sys.argv[1]); kap = float(sys.argv[2]); u0, u1 = float(sys.argv[3]), float(sys.argv[4])
    npts = int(sys.argv[5]); L = float(sys.argv[6])
    c = C.centre(K)
    if sys.argv[7] == 'theta':
        th = kap; e = np.array([math.cos(th), math.sin(th)]); s = c
    else:
        z = dict(np.load(sys.argv[7])); e = np.array([math.cos(float(z['theta'])), math.sin(float(z['theta']))])
        A = z['start'] + z['rho_s'][:, None]*e[None, :]
        lp = A[:, 1]; lD = math.log(float(z['K'])/2) - A[:, 0] - A[:, 1]
        o = np.argsort(lD - lp)
        SD.REF['kappa'] = (lD - lp)[o]; SD.REF['sigma'] = ((lp + lD)/2)[o]
        At = SD.target(kap, K); v = At - c; R = float(np.hypot(*v)); e = v/R
        th = math.atan2(e[1], e[0]); s = c + (R - 8.0)*e
    ray = CC.ray_job((K, s, [th]))[0]
    rs = ray['rho_s']
    us = np.linspace(u0, u1, npts)
    rows = []
    for u in us:
        P = s + rs*(1 - 10.0**(-u))*e
        oo = C.shot(P[0], P[1], K, want=2)
        rows.append((u, oo[3], oo[12], oo[2], oo[10], oo[5], oo[0], oo[1], P[0], P[1]))
    rows = np.array(rows)
    print('K=%.0e kappa/theta=%.9f ray angle %.9f, stable curve at rho_s=%.6f from the start; %d samples u in [%g, %g]'
          % (K, kap, th, rs, npts, u0, u1))
    print('all return-side with both phases: %s; max lift check %.1e' % (bool(np.all((rows[:, 6] == -1) & (rows[:, 7] == 2))), np.max(rows[:, 4])))
    for col, name in ((1, 'It'), (2, 'It_raw'), (3, 'I (cut)')):
        f = rows[:, col] - L
        ch = np.where(f[1:]*f[:-1] < 0)[0]
        locs = [rows[k, 0] + f[k]/(f[k] - f[k + 1])*(rows[k + 1, 0] - rows[k, 0]) for k in ch]
        print('  %-22s crossings of %g at u = %s' % (name, L, ', '.join('%.7f' % x for x in locs)))
    It = rows[:, 1]
    d = np.diff(It)
    sg = np.sign(d); ext = np.where(sg[1:] != sg[:-1])[0] + 1
    print('  It local extrema along the grid: %s' % ', '.join('u=%.5f It=%.6f' % (rows[k, 0], It[k]) for k in ext))
    print('  slope ratio log(k_R/k_L) at the It crossings: %s' % ', '.join(
        '%.4f' % np.interp(x, rows[:, 0], rows[:, 5]) for x in
        [rows[k, 0] + (It[k] - L)/(It[k] - It[k + 1])*(rows[k + 1, 0] - rows[k, 0]) for k in np.where((It[1:] - L)*(It[:-1] - L) < 0)[0]]))
    if os.environ.get('RP_SCRATCH'):
        import rp_lib as R
        for fm in (0.5, 0.6):
            R.lib().set_fmid(fm)
            th_, I_ = [], []
            for r in rows:
                q = R.shot((r[8], r[9]), (0.0, 0.0), K, 1)
                th_.append(q[4] if (q[0] == -1 and q[1] == 1) else np.nan); I_.append(q[2])
            for a, name in ((np.array(th_), 'Theta f=%.1f (rp_shoot)' % fm), (np.array(I_), 'I (rp_shoot)')):
                f = a - L
                ch = np.where(f[1:]*f[:-1] < 0)[0]
                locs = [rows[k, 0] + f[k]/(f[k] - f[k + 1])*(rows[k + 1, 0] - rows[k, 0]) for k in ch]
                print('  %-22s crossings of %g at u = %s' % (name, L, ', '.join('%.7f' % x for x in locs)))
    if len(sys.argv) > 8:
        np.savez(sys.argv[8], rows=rows, K=K, kappa=kap, theta=th, start=s, rho_s=rs)


if __name__ == '__main__':
    main()
