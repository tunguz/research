"""Acid test of the conventions: first variation between exact neighbouring solutions. FLOATING POINT.

At a subsample of crossings of ms_K<K>_n<n>.npz, recompute the order-n solution on the rays theta +- dth at the
same K, and on the same ray at K exp(+-dt), each by locating the stable curve rho_s on that ray (bisection,
side-only shots) and then It = n + 1 in w = log(rho_s - rho). Central differences of U_L, U_R and log K then test
    dU_L + kappa dU_R = (2/3)(ell + 1 + kappa) d log K          (ADS_VARIATION.md (1), k_L = 1, k_R = kappa)
with kappa, ell at the centre crossing. Reported relative residuals:
    circle:  (dU_L + kappa dU_R)/|dU_L|            K-direction: (dU_L + kappa dU_R)/((2/3)(ell+1+kappa) dlogK) - 1

Run:  python ms_acid.py DATA_DIR OUT_TXT stride dth dt procs      (needs MS_LIB)
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import ms_lib as M  # noqa: E402
from ms_surface import refine  # noqa: E402


def rho_stable(c, th, K, rho_guess):
    e = np.array([math.cos(th), math.sin(th)])
    def ret(r):
        A = c + r*e
        if A[0] >= -1e-12:
            return False
        return M.shot(A[0], A[1], K, want=0)[0] == -1
    a, b = rho_guess*(1 - 1e-3), rho_guess*(1 + 1e-3)
    for _ in range(40):
        if ret(a):
            break
        a = rho_guess - 2*(rho_guess - a)
    for _ in range(40):
        if not ret(b):
            break
        b = rho_guess + 2*(b - rho_guess)
    for _ in range(80):
        mid = 0.5*(a + b)
        if mid == a or mid == b:
            break
        if ret(mid):
            a = mid
        else:
            b = mid
    return a


def solve(c, th, K, n, rho_guess, d_guess):
    rs = rho_stable(c, th, K, rho_guess)
    e = np.array([math.cos(th), math.sin(th)])
    def It(d):
        A = c + (rs - d)*e
        o = M.shot(A[0], A[1], K)
        return o[3] - (n + 1) if o[1] == 2 else None
    lo, hi = d_guess/1.5, d_guess*1.5
    flo, fhi = It(lo), It(hi)
    for _ in range(30):
        if flo is not None and fhi is not None and flo*fhi < 0:
            break
        lo, hi = lo/1.5, hi*1.5
        flo, fhi = It(lo), It(hi)
    if flo is None or fhi is None or flo*fhi > 0:
        return None
    r = refine(K, c, th, rs, n, lo, hi)
    return r


def job(args):
    fn, idx, dth, dt = args
    z = dict(np.load(fn))
    K, c, n = float(z['K']), z['c'], int(z['n'])
    out = []
    for j in idx:
        th = float(z['th'][j]); d0 = float(z['d'][j]); o0 = z['out'][j]; A0 = z['A'][j]
        rho0 = float(np.hypot(*(A0 - c))) + d0
        kap, ell = math.exp(o0[16]), o0[17]
        UL0 = 2*A0[0] + A0[1]
        U = {}
        okall = True
        for key, (thx, Kx, cx) in {'a+': (th + dth, K, c), 'a-': (th - dth, K, c),
                                   't+': (th, K*math.exp(dt), M.centre(K*math.exp(dt))),
                                   't-': (th, K*math.exp(-dt), M.centre(K*math.exp(-dt)))}.items():
            r = solve(cx, thx, Kx, n, rho0 + float(np.hypot(*(cx - c))), d0)
            if r is None or r['out'][6] <= 0 or r['out'][7] <= 0:
                okall = False; break
            U[key] = (2*r['A'][0] + r['A'][1], 2*math.log(r['out'][6]) + math.log(r['out'][7]), r['res'])
        if not okall:
            out.append((K, n, th, float('nan'), float('nan'), d0, kap)); continue
        dULa = U['a+'][0] - U['a-'][0]; dURa = U['a+'][1] - U['a-'][1]
        rc = (dULa + kap*dURa)/abs(dULa)
        dULt = U['t+'][0] - U['t-'][0]; dURt = U['t+'][1] - U['t-'][1]
        rhs = (2.0/3.0)*(ell + 1 + kap)*(2*dt)
        rt = (dULt + kap*dURt)/rhs - 1
        out.append((K, n, th, rc, rt, d0, kap))
    return out


def main():
    d = pathlib.Path(sys.argv[1]); outtxt = sys.argv[2]
    stride = int(sys.argv[3]); dth = float(sys.argv[4]); dt = float(sys.argv[5]); procs = int(sys.argv[6])
    files = sorted(d.glob('ms_K*_n*.npz'), key=lambda p: (float(p.stem.split('_')[1][1:]), int(p.stem.split('_')[2][1:])))
    jobs = []
    for f in files:
        N = len(np.load(f)['th'])
        jobs.append((f, list(range(stride//2, N, stride)), dth, dt))
    with Pool(procs) as pool:
        res = pool.map(job, jobs, chunksize=1)
    with open(outtxt, 'w') as fh:
        fh.write('# K n theta resid_circle resid_K depth kappa\n')
        for r in res:
            for row in r:
                fh.write('%.8g %d %.6f %.3e %.3e %.3e %.4e\n' % row)
    print('# per (K, n): median and max |residual|, circle and K-direction')
    for r in res:
        a = np.array([x[3] for x in r]); b = np.array([x[4] for x in r])
        g = np.isfinite(a) & np.isfinite(b)
        if g.any():
            print('K=%-8g n=%2d  points %2d/%2d  circle med %.1e max %.1e   K-dir med %.1e max %.1e'
                  % (r[0][0], r[0][1], g.sum(), len(r), np.median(np.abs(a[g])), np.abs(a[g]).max(),
                     np.median(np.abs(b[g])), np.abs(b[g]).max()))
        else:
            print('K=%-8g n=%2d  no point' % (r[0][0], r[0][1]))


if __name__ == '__main__':
    main()
