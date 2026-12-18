"""Radial phase study: the centre c(K) on a fine K grid. FLOATING POINT (the Jacobi formula is evaluated in mpmath).

For each K:
  * Theta_c = Theta(c(K)) from the shooter (mean of two points 1e-8 off the affine locus) and from the explicit
    formula of the constant profile (f = 1/2 only): with b = 1 - 3 m_-, nu(nu + 7) + 28/3 = 10/(3b) and
    W = 2F1(-nu, nu + 7; 4; (1 + xi)/2) the mode regular at the left axis (xi in [-1, 1]),
        Theta_c = 2 psi/pi (mod 1),   psi = arg( sqrt(b) W'(0) + i sqrt(10 m_-) W(0) ),
    the integer part fixed by continuity (Theta_c = n + 1 exactly at K = K_n);
  * the gradient g and Hessian H of Theta at c(K) in the scaled frame (central differences, step 1e-4), the
    components of g along and across the affine locus d0 = 0, the depth of the dip below Theta_c,
    0.5 g.H^{-1}.g, and its offset |H^{-1} g| (scaled units).

Output: OUT/rp_centre_f<f>.txt
Run:    python3 rp_centre.py SCRATCH OUT F [processes]
"""
import math
import os
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1]).resolve()
OUT = pathlib.Path(sys.argv[2])
F = float(sys.argv[3])
os.environ['RP_SCRATCH'] = str(SCRATCH)
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import rp_lib as L      # noqa: E402


def theta_c_formula(K):
    import mpmath as mp
    mp.mp.dps = 30
    m = L.lower_root(K)
    b = 1 - 3*m
    nu0 = L.jacobi_index(K)

    def frac(nu):
        z = mp.mpf(1)/2
        W = mp.hyp2f1(-nu, nu + 7, 4, z)
        Wxi = (-nu)*(nu + 7)/mp.mpf(8)*mp.hyp2f1(1 - nu, nu + 8, 5, z)
        psi = mp.atan2(mp.sqrt(10*m)*W, mp.sqrt(b)*Wxi) % mp.pi
        return float((2*psi/mp.pi) % 1)
    try:
        return frac(mp.mpf(nu0))
    except ValueError:
        # nu within rounding of an integer (a resonance): the series nearly terminates; average two neighbours
        a, c = frac(mp.mpf(nu0) + mp.mpf('1e-9')), frac(mp.mpf(nu0) - mp.mpf('1e-9'))
        return (a + ((c - a + 0.5) % 1 - 0.5)/2) % 1


def job(K):
    L.lib().set_fmid(F)
    fr = L.Frame(K)
    J = fr.J

    def th(X):
        A = fr.Ahom + J @ X
        o = L.shot((float(fr.Ac[0]), float(fr.Ac[1])), (float(A[0] - fr.Ac[0]), float(A[1] - fr.Ac[1])), K)
        return o[4] if (o[0] == -1 and o[1] == 1) else np.nan
    X0 = fr.Xc
    # affine-locus normal at c in A coordinates, mapped to the scaled frame
    g_, p_ = fr.mlow, 2*fr.mlow*(1 - fr.mlow)
    gd = np.array([-K/(2*g_*p_) + 2*g_*(p_ + 1 - 2*g_), -K/(2*g_*p_) - 2*p_*(1 - g_)])   # grad_A d0
    gdX = J.T @ gd                                                                        # grad_X d0
    nX = gdX/np.linalg.norm(gdX)
    tX = np.array([-nX[1], nX[0]])
    T0 = 0.5*(th(X0 + 1e-8*nX) + th(X0 - 1e-8*nX))
    h = 1e-4
    e1, e2 = np.array([1.0, 0]), np.array([0, 1.0])
    v = {}
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            if i == 0 and j == 0:
                v[i, j] = T0
            else:
                v[i, j] = th(X0 + h*(i*e1 + j*e2))
    g = np.array([(v[1, 0] - v[-1, 0])/(2*h), (v[0, 1] - v[0, -1])/(2*h)])
    H = np.array([[(v[1, 0] + v[-1, 0] - 2*T0)/h**2, (v[1, 1] - v[1, -1] - v[-1, 1] + v[-1, -1])/(4*h**2)],
                  [0, (v[0, 1] + v[0, -1] - 2*T0)/h**2]])
    H[1, 0] = H[0, 1]
    try:
        Hi = np.linalg.inv(H)
        dip = 0.5*g @ Hi @ g
        off = float(np.linalg.norm(Hi @ g))
    except np.linalg.LinAlgError:
        dip, off = np.nan, np.nan
    eig = np.linalg.eigvalsh(H)
    frm = theta_c_formula(K) if abs(F - 0.5) < 1e-12 else np.nan
    return K, fr.gam, T0, frm, g @ nX, g @ tX, dip, off, eig[0], eig[1], L.jacobi_index(K) + 1


def main():
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    Ks = list(np.geomspace(1e-4, 0.03, 60)) + list(L.KSTAR - np.geomspace(L.KSTAR - 0.0301, 2e-6, 340))
    Ks += [L.K_res(n) for n in range(0, 12)]
    Ks += [L.K_res(n)*(1 + s) for n in range(0, 8) for s in (-1e-6, 1e-6)]
    Ks = sorted(set(Ks))
    with Pool(procs) as pool:
        res = pool.map(job, Ks, chunksize=4)
    OUT.mkdir(parents=True, exist_ok=True)
    kres = {L.K_res(n): n for n in range(0, 12)}
    with open(OUT / ('rp_centre_f%.2f.txt' % F), 'w') as f:
        f.write('# Theta at the centre c(K), f = %.2f, frame 1. FLOATING POINT (Jacobi formula: mpmath).\n' % F)
        f.write('# K gamma Theta_c frac(formula)-frac(Theta_c) g_across(d0) g_along(affine) dip=0.5gH^-1g |H^-1g| '
                'eigH_min eigH_max JacobiIndex+1 [resonance n]\n')
        for r in res:
            K, gam, T0, frm, ga, gt, dip, off, e0, e1, jac = r
            dfr = (frm - (T0 % 1) + 0.5) % 1 - 0.5 if np.isfinite(frm) else np.nan
            tag = ''
            for kr, n in kres.items():
                if abs(K - kr) < 1e-15:
                    tag = ' K_%d' % n
            f.write('%.12f %.5f %.9f %+.1e %+.5e %+.2e %.3e %.3e %.4e %.4e %.6f%s\n'
                    % (K, gam, T0, dfr, ga, gt, dip, off, e0, e1, jac, tag))
    print('wrote', OUT / ('rp_centre_f%.2f.txt' % F))


if __name__ == '__main__':
    main()
