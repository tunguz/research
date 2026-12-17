"""The corner K -> K_*: convergence of the finite-K order sets to the limiting curves (floating point).

For each traced level K (ho_trace.py output) and each order n present there, the order-n set meets the
normal through the homogeneous shot A_hom (scaled point (0, 0), normal along -mu) at its Kerr resonance
(an affine profile, nu ~ 0). Its scaled position mu_K^fin(n, K) = -d_n is compared with the limiting
Kerr vertex mu_K^lim(tau) of the BOUNDED_DEFICIT limit circle mapped to the axis plane (ho_limit.py),
at the same scaled level tau = b_n^-2 log(K_*/K). The relative error should tend to zero as gamma -> 0
at fixed tau. Writes OUT/ho_corner.txt.

Run:  python3 ho_corner.py SCRATCH OUT
"""
import glob
import math
import pathlib
import sys

import numpy as np

import ho_analysis as H
import ho_limit as LM

KSTAR = 32/729


def kerr_lim(tau):
    om, rows = LM.curve(tau, npts=8)
    C, sm, lg = LM.closed_curve(rows)
    return sm[0, 0], math.exp(-math.pi*om)


def main():
    scr = pathlib.Path(sys.argv[1])
    out = pathlib.Path(sys.argv[2])
    files = sorted(glob.glob(str(scr / 'ho_trace_K*_b+1.npz')))
    lines = ['# K gamma n tau eps_n  mu_K(finite)  mu_K(limit)  rel.err   (Kerr resonance on the A_hom normal)']
    for f in files:
        K = float(f.split('_K')[1].split('_b')[0])
        g, o = H.gam_om(K)
        if g > 0.25:
            continue
        z = np.load(f)
        D, I = z['D'], z['I'][0]
        ok = np.isfinite(I)
        ns = [n for n in range(4, 400) if K <= H.Kn(n) and H.eps_n(n, K) >= 1e-3]
        step = max(1, len(ns)//6)
        for n in ns[::step]:
            e = H.eps_n(n, K)
            cnt, d, gap = H.crossings(I[ok], D[ok], n + 1)
            if cnt != 1:
                continue
            l = n + 3
            b = 10/(3*l*(l + 1) - 8)
            tau = math.log(KSTAR/K)/b**2
            if tau < 4.0:
                continue
            ml, el = kerr_lim(tau)
            lines.append('%.9g %.4f %3d %8.2f %.3e %+.4f %+.4f %+.3f' % (K, g, n, tau, e, -d, ml, (-d - ml)/abs(ml)))
    txt = '\n'.join(lines) + '\n'
    (out / 'ho_corner.txt').write_text(txt)
    print(txt)


if __name__ == '__main__':
    main()
