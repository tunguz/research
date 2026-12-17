"""Experiment 1: the stable curve, its transversality margin and the real depth near it.

For each K in a list of census levels and each sign, this script

1. traces the zero set of Phi (the "stable curve": axis data whose regular shot tends to
   E_+ = (r, G, A, u, v) = (2 gamma, m, 0, 0, 0)) in the plane A = (log g, log p) at fixed K,
   from the homogeneous shot A_hom = (log m, log 2m(1-m)) along each branch towards the double
   end A_dbl = (log(1-2m), log(gamma^4 + 4m(1-2m))). Points are located by bisection on the
   finite witness of research/detached/general/halfline_order.md section 3 (escape: G^2 P > A(K);
   return: U_s < 0 or r < -2), in long double;

2. computes at every curve point the gradient of the stable offset in the normalization
       Phi~(A) = lim_{s -> oo} e^{-gamma s} l.(X(s) - X_st(s)),
   where s is proper distance from the axis (unit axis slope), X = (r, G, A, u, v) and l is the
   left eigenvector of the linearization at E_+ for the unstable eigenvalue gamma, normalized
   by l_A = 1 (so Phi~ is the coefficient of e^{gamma s} in G_s). On the curve
       grad Phi~ = lim e^{-gamma s} l.dX(s)/dA  (variational equations, exp1_shoot.cpp);

3. samples a real phase I along the normal on the return side, at distances d = 1e-14 ... 1,
   with its gradient in A by central differences. I has the integer levels of the phase of
   UNIFORM_SHOT.md (order-n solutions are exactly I = n + 1), but its fractional part is the
   angle between the left mode and the regular right direction transported back to the exit
   section l.(X - E+) = -1e-3, measured in the coordinates in which the linearization at E+ is a
   uniform rotation (see exp1_shoot.cpp). The UNIFORM_SHOT phase itself is a staircase (the
   singular right mode dominates at its cut) and is kept only as a check. The real depth is
   eps(A) = exp(-pi gamma I(A)/omega), so that eps = eps_n = exp(-(n+1) pi gamma/omega) exactly
   on the order-n solutions.

Output: one compressed .npz per (K, branch) in the scratch directory, read by exp1_analysis.py.

Run:  python3 exp1_depth.py SCRATCH [processes, default 8]
(the shared library is built from exp1_shoot.cpp into SCRATCH/build).
"""
import ctypes
import math
import os
import pathlib
import subprocess
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
KS = [0.0001, 0.001, 0.004, 0.01, 0.016, 0.02, 0.026, 0.03, 0.032, 0.034, 0.036, 0.038, 0.04]
SCRATCH = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'exp1_scratch'
LIB = SCRATCH / 'build' / 'libexp1shoot.so'
_lib = None


def build():
    LIB.parent.mkdir(parents=True, exist_ok=True)
    src = HERE / 'exp1_shoot.cpp'
    if not LIB.exists() or LIB.stat().st_mtime < src.stat().st_mtime:
        subprocess.run(['clang++', '-O3', '-std=c++20', '-shared', '-fPIC', str(src), '-o', str(LIB)],
                       check=True)


def lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(str(LIB))
        _lib.shot.argtypes = [ctypes.c_double]*5 + [ctypes.c_int, ctypes.c_double,
                                                    ctypes.POINTER(ctypes.c_double)]
        _lib.shot_var.argtypes = [ctypes.c_double]*6 + [ctypes.c_int, ctypes.POINTER(ctypes.c_double)]
        _lib.shot_var.restype = ctypes.c_int
        _lib.constants.argtypes = [ctypes.c_double, ctypes.POINTER(ctypes.c_double)]
    return _lib


def constants(K):
    out = (ctypes.c_double*4)()
    lib().constants(K, out)
    m, gam, om, AK = list(out)
    return m, gam, om, AK


def shot(hi, lo, K, mode=1, smax=6000.0):
    """hi, lo: double-double pairs for A = (log g, log p)."""
    out = (ctypes.c_double*16)()
    lib().shot(hi[0], lo[0], hi[1], lo[1], K, mode, smax, out)
    return np.array(out[:16])


def var_grad(hi, lo, K, gam):
    """grad Phi~ at a point on the stable curve, from the variational equations."""
    nmax = 200
    out = (ctypes.c_double*(4*nmax))()
    n = lib().shot_var(hi[0], lo[0], hi[1], lo[1], K, 1e5, nmax, out)
    rec = np.array(out[:4*n]).reshape(n, 4)
    if n == 0:
        return None, None
    raw = np.abs(rec[:, 3])*np.exp(rec[:, 0])            # unscaled unstable deviation
    ok = np.where(raw < 1e-6)[0]
    if len(ok) < 4:
        return None, None
    j = ok[-1]
    gv = rec[j, 1:3]
    # convergence estimate: change over the last 4 units of gamma*s
    j0 = ok[max(0, len(ok) - 5)]
    err = float(np.max(np.abs(rec[j, 1:3] - rec[j0, 1:3]))/max(1e-300, np.max(np.abs(gv))))
    return gv, dict(gs=float(rec[j, 0]), err=err)


def two_sum(a, b):
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


def side_at(base, nu, t, K):
    o = shot(base, (t*nu[0], t*nu[1]), K, mode=0)
    return int(o[0]), o


def bisect_normal(base, nu, K, w):
    """Find t in [-w, w] with the side change on base + t nu. Returns (t, info) or (None, None)."""
    a, b = -w, w
    sa, oa = side_at(base, nu, a, K)
    sb, ob = side_at(base, nu, b, K)
    tries = 0
    while not (sa == -1 and sb == 1) and tries < 6:
        if sa == 1 and sb == 1:
            a -= (b - a); sa, oa = side_at(base, nu, a, K)
        elif sa == -1 and sb == -1:
            b += (b - a); sb, ob = side_at(base, nu, b, K)
        else:
            return None, None
        tries += 1
    if not (sa == -1 and sb == 1):
        return None, None
    info = None
    for _ in range(90):
        c = 0.5*(a + b)
        if c == a or c == b:
            break
        sc, oc = side_at(base, nu, c, K)
        if sc == 0:
            return None, None
        if sc == -1:
            a, oa = c, oc
        else:
            b, ob = c, oc
        info = oa
    return 0.5*(a + b), info


def trace(job):
    """Trace one branch of the stable curve at K and sample the real phase along its normals."""
    K, branch = job
    m, gam, om, AK = constants(K)
    t0 = time.time()
    Ahom = np.array([math.log(m), math.log(2*m*(1 - m))])
    Adbl = np.array([math.log(1 - 2*m), math.log(gam**4 + 4*m*(1 - 2*m))])
    gv, inf = var_grad((Ahom[0], Ahom[1]), (0.0, 0.0), K, gam)
    nu = gv/np.linalg.norm(gv)
    # orientation: nu points to the escape side
    if side_at((Ahom[0], Ahom[1]), nu, 1e-6, K)[0] != 1:
        nu = -nu
    tau = np.array([-nu[1], nu[0]])*branch
    pts = []                                   # (hi pair, lo pair)
    hi, lo = (Ahom[0], Ahom[1]), (0.0, 0.0)
    pts.append(dict(hi=hi, lo=lo, grad=gv, nu=nu, tau=tau, gs=inf['gs'], gerr=inf['err'],
                    rmin=float('nan'), tneg=0.0))
    h = 0.004
    while len(pts) < 900:
        P = pts[-1]
        A = np.array(P['hi']) + np.array(P['lo'])
        pred = A + h*P['tau']
        base = (float(pred[0]), float(pred[1]))
        t, info = bisect_normal(base, P['nu'], K, max(1e-4, 0.3*h))
        if t is None:
            if h < 1e-4:
                break
            h *= 0.5
            continue
        s0, r0 = two_sum(base[0], t*P['nu'][0])
        s1, r1 = two_sum(base[1], t*P['nu'][1])
        hi, lo = (s0, s1), (r0, r1)
        gv, inf = var_grad(hi, lo, K, gam)
        if gv is None:
            if h < 1e-4:
                break
            h *= 0.5
            continue
        nn = gv/np.linalg.norm(gv)
        if np.dot(nn, P['nu']) < 0:
            nn = -nn
        ang = math.acos(max(-1.0, min(1.0, float(np.dot(nn, P['nu'])))))
        if ang > 0.06 and h > 2e-5:
            h *= 0.5
            continue
        tt = np.array([-nn[1], nn[0]])
        if np.dot(tt, P['tau']) < 0:
            tt = -tt
        pts.append(dict(hi=hi, lo=lo, grad=gv, nu=nn, tau=tt, gs=inf['gs'], gerr=inf['err'],
                        rmin=float(info[4]), tneg=float(info[5])))
        if ang < 0.015:
            h = min(h*1.5, 0.03)
        if gam*info[5] > 9 or s0 < -12 or s1 < -14 or s1 > 4:
            break
        # stop a few points after passing the double end A_dbl (first sign change of G''(0))
        gg, pp = math.exp(s0 + r0), math.exp(s1 + r1)
        d0 = K/(2*gg*pp) - 2*(1 - gg)*(pp - gg)
        if len(pts) > 5:
            if 'sgn0' not in pts[0]:
                pts[0]['sgn0'] = math.copysign(1.0, d0)
            if math.copysign(1.0, d0) != pts[0]['sgn0']:
                passed = pts[0].get('passed', 0) + 1
                pts[0]['passed'] = passed
                if passed >= 4:
                    break
    # ---------------------------------------------------------------- normal samples of I
    D = 10.0**np.arange(-14, 0.01, 0.25)
    n = len(pts)
    I = np.full((n, len(D)), np.nan)
    IU = np.full((n, len(D)), np.nan)
    GI = np.full((n, len(D), 2), np.nan)
    SL = np.full((n, len(D)), np.nan)          # log slope ratio at the cut
    for i, P in enumerate(pts):
        nu = P['nu']
        for k, d in enumerate(D):
            lo0 = (P['lo'][0] - d*nu[0], P['lo'][1] - d*nu[1])
            o = shot(P['hi'], lo0, K, mode=1)
            if o[0] != -1 or o[1] != 1:
                break
            I[i, k] = o[14]
            IU[i, k] = o[2]
            SL[i, k] = o[10]
            hfd = 1e-4*d
            gI = []
            for e in ((1, 0), (0, 1)):
                op = shot(P['hi'], (lo0[0] + hfd*e[0], lo0[1] + hfd*e[1]), K, mode=1)
                om_ = shot(P['hi'], (lo0[0] - hfd*e[0], lo0[1] - hfd*e[1]), K, mode=1)
                if op[1] != 1 or om_[1] != 1:
                    gI.append(np.nan)
                else:
                    dI = op[14] - om_[14]
                    dI -= round(dI)      # a rounding slip of the integer part within 1e-10 of a match
                    gI.append(dI/(2*hfd))
            GI[i, k] = gI
            if o[14] < 1.2:
                break
    A = np.array([np.array(P['hi']) + np.array(P['lo']) for P in pts])
    np.savez_compressed(SCRATCH / ('trace_K%g_b%+d.npz' % (K, branch)),
                        K=K, branch=branch, m=m, gam=gam, om=om, A=A,
                        Ahi=np.array([P['hi'] for P in pts]), Alo=np.array([P['lo'] for P in pts]),
                        grad=np.array([P['grad'] for P in pts]), nu=np.array([P['nu'] for P in pts]),
                        tau=np.array([P['tau'] for P in pts]), gs=np.array([P['gs'] for P in pts]),
                        gerr=np.array([P['gerr'] for P in pts]), rmin=np.array([P['rmin'] for P in pts]),
                        tneg=np.array([P['tneg'] for P in pts]), D=D, I=I, IU=IU, GI=GI, SL=SL,
                        Ahom=Ahom, Adbl=Adbl)
    return '%g %+d: %d points, %.0f s' % (K, branch, n, time.time() - t0)


def main():
    SCRATCH.mkdir(parents=True, exist_ok=True)
    build()
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    ks = [float(x) for x in os.environ.get('EXP1_KS', '').split(',') if x] or KS
    jobs = [(K, b) for K in ks for b in (1, -1)]
    with Pool(procs) as pool:
        for msg in pool.imap_unordered(trace, jobs):
            print(msg, flush=True)


if __name__ == '__main__':
    main()
