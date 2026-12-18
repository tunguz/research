"""Hand-over map, pass 1: the stable curve and the real depth along its normals, in SCALED coordinates.

This is a re-parametrization of the Experiment 1 tracer (review/depth-experiments-2026-12-17/exp1_depth.py),
using the same long-double shooter exp1_shoot.cpp (compiled into SCRATCH/libexp1shoot.so). Floating point only.

Scaled coordinates (NEAR_EXTREMAL_LIMIT.md, section 1):
    F = log g = F0 + gamma^(3/2) nu,   U = log(g^2 p) = U0 + gamma^2 mu,
    F0 = log m, U0 = log(2 m^3 (1 - m)),
so that A = (log g, log p) = (F, U - 2F). As K -> K_* the stable curve tends to the oval
    C0 nu^2 = -mu sqrt(1 + 2 mu/15),  C0 = sqrt(30)/pi,  -15/2 <= mu <= 0,
through the homogeneous shot (0, 0) and the double end D = (-15/2, 0). Geometry (normals, arclength,
curvature, medial axis) is Euclidean in (mu, nu); this makes the tube and the depth samples uniform in K.

For each K and branch (+1/-1) this script
  1. traces the zero set of Phi from A_hom towards A_dbl (bisection on the witness of the shooter);
  2. computes grad Phi~ on the curve (variational equations), and the scaled unit normal n (escape side);
  3. samples on the return side A - delta n, delta = 1e-13 ... 4 (scaled units, 8 per decade plus a
     linear tail), the real phase I (out[14] of the shooter), the slope ratio at the cut (out[10]) and
     the side flag. The real depth is eps = exp(-pi gamma I/omega).

Output: SCRATCH/ho_trace_K<K>_b<branch>.npz.

Run:  python3 ho_trace.py SCRATCH K1,K2,... [processes, default 4]
"""
import ctypes
import math
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path('ho_scratch')
LIB = SCRATCH / 'libexp1shoot.so'
_lib = None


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
    return tuple(out)


def shot(hi, lo, K, mode=1, smax=20000.0):
    out = (ctypes.c_double*16)()
    lib().shot(hi[0], lo[0], hi[1], lo[1], K, mode, smax, out)
    return np.array(out[:16])


def var_grad(hi, lo, K):
    nmax = 200
    out = (ctypes.c_double*(4*nmax))()
    n = lib().shot_var(hi[0], lo[0], hi[1], lo[1], K, 1e6, nmax, out)
    if n == 0:
        return None
    rec = np.array(out[:4*n]).reshape(n, 4)
    raw = np.abs(rec[:, 3])*np.exp(rec[:, 0])
    ok = np.where(raw < 1e-6)[0]
    if len(ok) < 4:
        return None
    return rec[ok[-1], 1:3]


def two_sum(a, b):
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


class Frame:
    """Scaled frame at level K: A = A_hom + J (mu, nu)."""

    def __init__(self, K):
        self.K = K
        m, gam, om, AK = constants(K)
        self.m, self.gam, self.om = m, gam, om
        F0, U0 = math.log(m), math.log(2*m**3*(1 - m))
        self.Ahom = np.array([F0, U0 - 2*F0])
        a, c = gam**2, gam**1.5
        # dA/dmu = (0, gam^2), dA/dnu = (gam^1.5, -2 gam^1.5)
        self.J = np.array([[0.0, c], [a, -2*c]])
        self.Jinv = np.linalg.inv(self.J)

    def to_scaled(self, A):
        return (np.asarray(A) - self.Ahom) @ self.Jinv.T

    def dirA(self, v):
        return self.J @ np.asarray(v)


def side_at(base, dA, t, K):
    o = shot(base, (t*dA[0], t*dA[1]), K, mode=0)
    return int(o[0]), o


def bisect_dir(base, dA, K, w):
    a, b = -w, w
    sa, _ = side_at(base, dA, a, K)
    sb, _ = side_at(base, dA, b, K)
    tries = 0
    while not (sa == -1 and sb == 1) and tries < 6:
        if sa == 1 and sb == 1:
            a -= (b - a); sa, _ = side_at(base, dA, a, K)
        elif sa == -1 and sb == -1:
            b += (b - a); sb, _ = side_at(base, dA, b, K)
        else:
            return None, None
        tries += 1
    if not (sa == -1 and sb == 1):
        return None, None
    info = None
    for _ in range(100):
        c = 0.5*(a + b)
        if c == a or c == b:
            break
        sc, oc = side_at(base, dA, c, K)
        if sc == 0:
            return None, None
        if sc == -1:
            a, info = c, oc
        else:
            b = c
    if info is None:
        info = side_at(base, dA, a, K)[1]
    return 0.5*(a + b), info


def trace(job):
    K, branch = job
    fr = Frame(K)
    gam = fr.gam
    t0 = time.time()
    hi, lo = (float(fr.Ahom[0]), float(fr.Ahom[1])), (0.0, 0.0)
    gA = var_grad(hi, lo, K)
    gs = fr.J.T @ gA
    nu = gs/np.linalg.norm(gs)
    if side_at(hi, fr.dirA(nu), 1e-7, K)[0] != 1:
        nu = -nu
    tau = np.array([-nu[1], nu[0]])*branch
    pts = [dict(hi=hi, lo=lo, gA=gA, gs=gs, nu=nu, tau=tau, rmin=2*gam, tneg=0.0)]
    h = 0.01
    hmax = 0.08
    while len(pts) < 1200:
        P = pts[-1]
        A = np.array(P['hi']) + np.array(P['lo'])
        pred = A + h*fr.dirA(P['tau'])
        base = (float(pred[0]), float(pred[1]))
        dA = fr.dirA(P['nu'])
        t, info = bisect_dir(base, dA, K, max(1e-4, 0.3*h))
        if t is None:
            if h < 2e-4:
                break
            h *= 0.5
            continue
        s0, r0 = two_sum(base[0], t*dA[0])
        s1, r1 = two_sum(base[1], t*dA[1])
        hi, lo = (s0, s1), (r0, r1)
        gA = var_grad(hi, lo, K)
        if gA is None:
            if h < 2e-4:
                break
            h *= 0.5
            continue
        gs = fr.J.T @ gA
        nn = gs/np.linalg.norm(gs)
        if np.dot(nn, P['nu']) < 0:
            nn = -nn
        ang = math.acos(max(-1.0, min(1.0, float(np.dot(nn, P['nu'])))))
        if ang > 0.05 and h > 2e-4:
            h *= 0.5
            continue
        tt = np.array([-nn[1], nn[0]])
        if np.dot(tt, P['tau']) < 0:
            tt = -tt
        pts.append(dict(hi=hi, lo=lo, gA=gA, gs=gs, nu=nn, tau=tt, rmin=float(info[4]), tneg=float(info[5])))
        if ang < 0.012:
            h = min(h*1.5, hmax)
        X = fr.to_scaled(np.array(hi) + np.array(lo))
        if abs(X[0]) > 40 or abs(X[1]) > 30 or gam*info[5] > 12:
            break
        gg, pp = math.exp(s0 + r0), math.exp(s1 + r1)
        d0 = K/(2*gg*pp) - 2*(1 - gg)*(pp - gg)
        if len(pts) > 5:
            if 'sgn0' not in pts[0]:
                pts[0]['sgn0'] = math.copysign(1.0, d0)
            if math.copysign(1.0, d0) != pts[0]['sgn0']:
                pts[0]['passed'] = pts[0].get('passed', 0) + 1
                if pts[0]['passed'] >= 3:
                    break
    # ------------------------------------------------------------- normal samples (scaled distance)
    D = np.concatenate([10.0**np.arange(-11, -0.999, 0.125), np.arange(0.125, 4.01, 0.0625)])
    n = len(pts)
    I = np.full((n, len(D)), np.nan)
    SL = np.full((n, len(D)), np.nan)
    for i, P in enumerate(pts):
        dA = fr.dirA(P['nu'])
        for k, d in enumerate(D):
            lo0 = (P['lo'][0] - d*dA[0], P['lo'][1] - d*dA[1])
            o = shot(P['hi'], lo0, K, mode=1)
            if o[0] != -1 or o[1] != 1:
                break
            I[i, k] = o[14]
            SL[i, k] = o[10]
            if o[14] < 1.05:
                break
    A = np.array([np.array(P['hi']) + np.array(P['lo']) for P in pts])
    X = fr.to_scaled(A)
    # ------------------------------------------------------------- ray samples from the centre c = A_-
    # (axis data of the lower homogeneous state at this K); delta = scaled distance from the curve point
    lo_, hi_ = 1e-9, 1.0/3
    for _ in range(200):
        mm = 0.5*(lo_ + hi_)
        if 8*mm**3*(1 - mm)**2*(1 - 2*mm) < K:
            lo_ = mm
        else:
            hi_ = mm
    mlow = 0.5*(lo_ + hi_)
    Ac = np.array([math.log(mlow), math.log(2*mlow*(1 - mlow))])
    Xc = fr.to_scaled(Ac)
    RD = []
    RI = np.full((n, 240), np.nan)
    RS = np.full((n, 240), np.nan)
    RL = np.zeros(n)
    for i, P in enumerate(pts):
        L = float(np.linalg.norm(X[i] - Xc))
        RL[i] = L
        u = (Xc - X[i])/L                                   # unit scaled direction towards the centre
        dl = np.concatenate([10.0**np.arange(-11, math.log10(0.05*L), 0.125), np.linspace(0.05*L, 0.985*L, 130)])
        dl = dl[:240]
        RD.append(np.pad(dl, (0, 240 - len(dl)), constant_values=np.nan))
        dA = fr.dirA(u)
        for k, d in enumerate(dl):
            lo0 = (P['lo'][0] + d*dA[0], P['lo'][1] + d*dA[1])
            o = shot(P['hi'], lo0, K, mode=1)
            if o[0] != -1 or o[1] != 1:
                RI[i, k] = -1.0 if o[0] == 1 else np.nan
                continue
            RI[i, k] = o[14]
            RS[i, k] = o[10]
    RD = np.array(RD)
    np.savez_compressed(SCRATCH / ('ho_trace_K%.7g_b%+d.npz' % (K, branch)),
                        K=K, branch=branch, m=fr.m, gam=gam, om=fr.om, A=A, X=X,
                        Ahi=np.array([P['hi'] for P in pts]), Alo=np.array([P['lo'] for P in pts]),
                        gA=np.array([P['gA'] for P in pts]), gs=np.array([P['gs'] for P in pts]),
                        nu=np.array([P['nu'] for P in pts]), tau=np.array([P['tau'] for P in pts]),
                        rmin=np.array([P['rmin'] for P in pts]), tneg=np.array([P['tneg'] for P in pts]),
                        D=D, I=I, SL=SL, J=fr.J, Xc=Xc, mlow=mlow, RD=RD, RI=RI, RS=RS, RL=RL)
    return '%.7g %+d: %d points, %.0f s' % (K, branch, n, time.time() - t0)


def main():
    ks = [float(x) for x in sys.argv[2].split(',')]
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    jobs = [(K, b) for K in ks for b in (1, -1)
            if not (SCRATCH / ('ho_trace_K%.7g_b%+d.npz' % (K, b))).exists()]
    with Pool(procs) as pool:
        for msg in pool.imap_unordered(trace, jobs):
            print(msg, flush=True)


if __name__ == '__main__':
    main()
