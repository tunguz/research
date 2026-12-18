"""Integer crossings of the basin minimum, and the convention test at the tangency points.  FLOATING POINT.

For each phase and order n: solve  min_A Theta(A, K) = n + 1  for K near the known top (K_n for even n,
M_n of odd_maxima.csv for odd n), by secant iteration in K with a warm-started Newton for the minimiser.
At the root (A*, K*) record:
  * K* against the known top, and the distance of A* from c(K*);
  * the A-Hessian H (axis-plane coordinates A = (log g, log p)) and dTheta/dK at fixed A;
  * the cap matrix C = H / (dTheta/dK).  Near the tangency the order-n surface is the graph
        K = K* - (1/2)(A - A*)^T C (A - A*) + ...,
    so C is a property of the order-n surface alone and must agree between the phases (WRITTEN ARGUMENT in
    the README, section 2).  H and dTheta/dK separately are convention-dependent (both scale by the factor kappa).

Run: python cv_tops.py ODDCSV OUTFILE n0,n1,... [phases]     (CX_LIB, RP_SCRATCH as in cv_phase.py)
"""
import csv
import math
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_newton as NW   # noqa: E402
import cv_phase as P     # noqa: E402
import rp_lib as RL      # noqa: E402


def tops(csvfile):
    M = {}
    with open(csvfile) as f:
        for row in csv.DictReader(f):
            M[int(row['order'])] = float(row['lower_M'])
    return M


def val(phase, K, A, lev):
    """Value with the centre point avoided (the divided mode is 0/0 at c(K))."""
    if np.linalg.norm(lev.X(A) - lev.Xc) < 1e-7:
        X = lev.X(A)
        return 0.5*(P.value(phase, K, lev.A(X + [1e-7, 0])) + P.value(phase, K, lev.A(X - [1e-7, 0])))
    return P.value(phase, K, A)


def minimiser(phase, K, X0):
    r = NW.newton(phase, K, X0, maxit=40, tol=1e-10)
    return r


def hessA(phase, K, A, h):
    lev = P.Level(K)
    f = {}
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            f[i, j] = val(phase, K, A + h*np.array([i, j], dtype=float), lev)
    g = np.array([(f[1, 0] - f[-1, 0])/(2*h), (f[0, 1] - f[0, -1])/(2*h)])
    H = np.array([[(f[1, 0] + f[-1, 0] - 2*f[0, 0])/h**2, (f[1, 1] - f[1, -1] - f[-1, 1] + f[-1, -1])/(4*h**2)],
                  [0.0, (f[0, 1] + f[0, -1] - 2*f[0, 0])/h**2]])
    H[1, 0] = H[0, 1]
    return f[0, 0], g, H


def job(args):
    phase, n, Ktop = args
    t0 = time.time()
    lev = P.Level(Ktop)
    X = lev.Xc + np.array([1e-3, 0.7e-3])*lev.fr.gam
    hist = []

    def m_of(K, X):
        r = minimiser(phase, K, X)
        return r

    if n % 2 == 0:
        # even order: the order-n set at K_n is the single point c(K_n) (README section 2); no root search
        A = lev.Ac.copy()
        out = dict(phase=phase, n=n, Ktop=Ktop, Kstar=Ktop, rel=0.0, A=A, dc=0.0, status='at c(K_n)', gn=np.nan,
                   iters=0)
        sc = 1e-3*lev.fr.gam**1.5
        for h in (2e-3, 5e-4):
            T0, g, H = hessA(phase, Ktop, A, h*sc/1e-3*1e-1)
            out['H_%g' % h] = H
            out['g_%g' % h] = g
            out['T'] = T0
        dK = 1e-7*Ktop
        fp = val(phase, Ktop + dK, A, P.Level(Ktop + dK))
        fm = val(phase, Ktop - dK, A, P.Level(Ktop - dK))
        out['dTdK'] = (fp - fm)/(2*dK)
        out['C'] = out['H_0.0005']/out['dTdK']
        out['time'] = time.time() - t0
        return out
    Ks = [Ktop*(1 - 2e-9), Ktop*(1 + 2e-9)]
    fs = []
    for K in Ks:
        r = m_of(K, X)
        X = r['X']
        fs.append(r['T'] - (n + 1))
        hist.append((K, r['T'], r['status'], r.get('gn', np.nan)))
    for it in range(12):
        K0, K1 = Ks[-2], Ks[-1]
        f0, f1 = fs[-2], fs[-1]
        if f1 == f0:
            break
        K2 = K1 - f1*(K1 - K0)/(f1 - f0)
        r = m_of(K2, X)
        X = r['X']
        Ks.append(K2)
        fs.append(r['T'] - (n + 1))
        hist.append((K2, r['T'], r['status'], r.get('gn', np.nan)))
        if abs(K2 - K1) < 1e-15*K2 or abs(fs[-1]) < 1e-13:
            break
    Kst = Ks[-1]
    lev = P.Level(Kst)
    A = lev.A(X)
    dc = float(np.linalg.norm(A - lev.Ac))
    out = dict(phase=phase, n=n, Ktop=Ktop, Kstar=Kst, rel=(Kst - Ktop)/Ktop, T=fs[-1] + n + 1, A=A, dc=dc,
               status=hist[-1][2], gn=hist[-1][3], iters=len(hist))
    # Hessian in A at two steps (consistency), dTheta/dK at fixed A
    sc = max(dc, 1e-3*lev.fr.gam**1.5)
    for h in (2e-3*sc, 5e-4*sc):
        T0, g, H = hessA(phase, Kst, A, h)
        out['H_%g' % (h/sc)] = H
        out['g_%g' % (h/sc)] = g
    dK = 1e-7*Kst
    fp = val(phase, Kst + dK, A, P.Level(Kst + dK))
    fm = val(phase, Kst - dK, A, P.Level(Kst - dK))
    out['dTdK'] = (fp - fm)/(2*dK)
    out['C'] = out['H_0.0005']/out['dTdK']
    out['time'] = time.time() - t0
    return out


def main():
    Mt = tops(sys.argv[1])
    outfile = sys.argv[2]
    ns = [int(x) for x in sys.argv[3].split(',')]
    phases = sys.argv[4].split(',') if len(sys.argv) > 4 else ['th50', 'th60', 'it']
    jobs = []
    for n in ns:
        Ktop = RL.K_res(n) if n % 2 == 0 else Mt[n]
        for ph in phases:
            jobs.append((ph, n, Ktop))
    with Pool(2) as pool:
        res = pool.map(job, jobs, chunksize=1)
    np.save(outfile, np.array(res, dtype=object), allow_pickle=True)
    for r in res:
        print('%-4s n=%d  K*=%.15g  top=%.15g  rel=%+.1e  minT-(n+1)=%+.1e  |A*-c|=%.3e  status=%s gn=%.1e  dT/dK=%.6g'
              % (r['phase'], r['n'], r['Kstar'], r['Ktop'], r['rel'], r['T'] - r['n'] - 1, r['dc'], r['status'],
                 r['gn'], r['dTdK']))
        print('      A*=(%.12f, %.12f)  H(A)=[[%.6g, %.6g], [., %.6g]]  C=H/(dT/dK)=[[%.6g, %.6g], [., %.6g]]  (%.0f s)'
              % (r['A'][0], r['A'][1], r['H_0.0005'][0, 0], r['H_0.0005'][0, 1], r['H_0.0005'][1, 1],
                 r['C'][0, 0], r['C'][0, 1], r['C'][1, 1], r['time']))


if __name__ == '__main__':
    main()
