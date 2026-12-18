"""Is there ANY matched time with a pointwise sign? The two-mode test (README section 3.3). FLOATING POINT.

On the core [a, b] = {|r| <= 3} of a shot, a matched time xi = xi_0 + eta with eta supported inside (a, b) changes
calV by L*eta = eta''' / 2 + 2 V eta' + V' eta, and for every solution Y of Y'' + V Y = 0

    int_a^b (L* eta) Y^2 ds = 0.

Hence calV_{xi_0 + eta} >= 0 on [a, b] for some such eta only if the 2x2 matrix
M_ij = int_a^b calV_{xi_0} Y_i Y_j ds  (Y_1, Y_2 a basis of solutions) is positive semi-definite; when the
solutions turn by at least pi on [a, b] this is also sufficient (Farkas: the nonnegative quadratic forms on a full
turn are sums of squares). The base xi_0 matters only through its jets at a and b:
  'dil'  dilation at both ends (xi_0 = s dS/S);
  'hyb'  dilation at a, translation at b (xi_0 = dS near b): M_hyb = M_dil + B(b), B the bilinear boundary form of
         eta = dS (1 - s/S) at b: B(Yi, Yj) = eta Yi'Yj' + eta V Yi Yj - eta'(Yi Yj' + Yi' Yj)/2 (eta'' = 0).
Also recorded: the end zones (r > 3 with dilation, r < -3 with translation) and a scan of tanh-step times
xi = dS (chi((s - s_c)/L) - chi0)/(chi1 - chi0) (passage-adapted), best over L*gamma in {0.5,1,2,4} and
(s_c - s_min) gamma in [-3, 3] (s_min = time of closest approach to E+).

Run: HF_LIB=SCRATCH/libhfshoot.so python3 hf_psd.py RAYFILE K OUTFILE [procs]
"""
import math
import os
import pickle
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.linalg import eigh

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hf_lib as H        # noqa: E402
import hf_core as HC      # noqa: E402
import rp_lib as L        # noqa: E402

RHO = np.concatenate([[0.03, 0.09], np.linspace(0.12, 0.95, 18), 1 - 10**(-np.arange(1.5, 7.0, 1.0))])


def rk4_basis(Vs, ds):
    """two solutions of Y'' + V Y = 0 on the grid, initial data (1,0) and (0,1) at the first point.
    Vs: series (n, >=3) of V at the grid points."""
    n = len(Vs)
    Vh = Vs[:, 0] + Vs[:, 1]*(ds/2) + Vs[:, 2]*(ds/2)**2 + (Vs[:, 3]*(ds/2)**3 if Vs.shape[1] > 3 else 0)
    out = np.zeros((2, n, 2))
    for b, y0 in enumerate(((1.0, 0.0), (0.0, 1.0))):
        y = np.array(y0)
        out[b, 0] = y
        for j in range(n - 1):
            f = lambda yy, V: np.array([yy[1], -V*yy[0]])
            k1 = f(y, Vs[j, 0])
            k2 = f(y + ds/2*k1, Vh[j])
            k3 = f(y + ds/2*k2, Vh[j])
            k4 = f(y + ds*k3, Vs[j + 1, 0])
            y = y + ds/6*(k1 + 2*k2 + 2*k3 + k4)
            out[b, j + 1] = y
    return out


def psd_info(M, G):
    """extreme values of int calV Y^2 / int Y^2 over solutions Y (generalized eigenvalues of (M, G)), and PSD flag"""
    w = eigh(0.5*(M + M.T), 0.5*(G + G.T), eigvals_only=True)
    return float(w[0]), float(w[1]), bool(w[0] >= 0)


def sample(K, base, dA, rho, R, gam):
    h = 1e-4*min(rho, R - rho, 0.05*R)
    res = HC.variation(K, base, dA, rho, h, ns=[], times=('sL', 'sR', 'dil'), times_hf=())
    if res is None:
        return None
    s, r = res['s'], res['r']
    D0 = H.Dense(base, (rho*dA[0], rho*dA[1]), K)
    j0 = int(round((s[0] - D0.s[0])/0.01))
    C = D0.C[j0:j0 + len(s)]
    Vs = H.V_series(C)
    V, Vp = Vs[:, 0], Vs[:, 1]
    dS, S = res['dS'], res['S']
    core = np.where(np.abs(r) <= 3)[0]
    ia, ib = core[0], core[-1]
    sl = slice(ia, ib + 1)
    cv_dil = res['times']['dil'][0]['calV']
    cv_sR = res['times']['sR'][0]['calV']
    cv_sL = res['times']['sL'][0]['calV']
    Yb = rk4_basis(Vs[sl], 0.01)                      # (2, m, 2): basis, point, (Y, Y')
    Y = Yb[:, :, 0]
    Yp = Yb[:, :, 1]
    M = np.array([[H.simpson(cv_dil[sl]*Y[i]*Y[j], 0.01) for j in range(2)] for i in range(2)])
    Gm = np.array([[H.simpson(Y[i]*Y[j], 0.01) for j in range(2)] for i in range(2)])
    # boundary form of eta = dS (1 - s/S) at b
    sb = s[ib]
    eta, etap = dS*(1 - sb/S), -dS/S
    Bf = np.array([[eta*Yp[i, -1]*Yp[j, -1] + eta*V[ib]*Y[i, -1]*Y[j, -1]
                    - 0.5*etap*(Y[i, -1]*Yp[j, -1] + Yp[i, -1]*Y[j, -1]) for j in range(2)] for i in range(2)])
    Mh = M + Bf
    Msl = np.array([[H.simpson(cv_sL[sl]*Y[i]*Y[j], 0.01) for j in range(2)] for i in range(2)])
    # end conditions with the regular end solutions (n-independent weights): left = the shot's own lambda = 0 mode,
    # right = the Robin solution carried back from the cut
    D0 = H.Dense(base, (rho*dA[0], rho*dA[1]), K)
    YL, _, _, _ = H.eigfun(D0, 0.0)
    YR, YRS = H.right_mode(D0, 0.0)
    YL = YL[j0:j0 + len(s)]
    YR = YR[j0:j0 + len(s)]
    nL = H.simpson(YL[sl]**2, 0.01)
    nR = H.simpson(YR[sl]**2, 0.01)
    zl = slice(0, ia + 1)
    zr = slice(ib, len(s))
    EL_dil = H.simpson(cv_dil[zl]*YL[zl]**2, 0.01)/nL
    EL_sL = H.simpson(cv_sL[zl]*YL[zl]**2, 0.01)/nL
    ER_dil = (H.simpson(cv_dil[zr]*YR[zr]**2, 0.01) + YRS**2*res['times']['dil'][0]['bd'])/nR
    ER_sR = (H.simpson(cv_sR[zr]*YR[zr]**2, 0.01) + YRS**2*res['times']['sR'][0]['bd'])/nR
    core_L = H.simpson(cv_dil[sl]*YL[sl]**2, 0.01)/nL
    ang = np.unwrap(np.arctan2(Y[1], Y[0]))
    sweep = float(abs(ang[-1] - ang[0]))
    zL = s < s[ia]
    zR = s > s[ib]
    endL = bool(np.all(cv_dil[zL] >= -1e-6*np.max(np.abs(cv_dil[zL])))) if zL.any() else True
    endR = bool(np.all(cv_sR[zR] >= -1e-6*np.max(np.abs(cv_sR[zR])))) if zR.any() else True
    endL_sL = bool(np.all(cv_sL[zL] >= -1e-6*np.max(np.abs(cv_sL[zL])))) if zL.any() else True
    # tanh steps
    smin = s[np.argmin(res['dist'])]
    best = (-np.inf, 1.0, np.nan, np.nan)
    cs = slice(ia, ib + 1)
    for Lw in (0.5/gam, 1/gam, 2/gam, 4/gam):
        for off in np.linspace(-3/gam, 3/gam, 13):
            c = smin + off
            x, x0, xS = (s - c)/Lw, -c/Lw, (S - c)/Lw
            nrm = 0.5*(math.tanh(xS) - math.tanh(x0))
            if nrm <= 0:
                continue
            t = np.tanh(x)
            se = 1 - t**2
            xi = dS*0.5*(t - math.tanh(x0))/nrm
            xi1 = dS*0.5*se/Lw/nrm
            xi3 = -dS*0.5*2*se*(se - 2*t**2)/Lw**3/nrm
            cv = cv_sL + xi*Vp + 2*xi1*V + 0.5*xi3
            c_ = cv[cs]
            ratio = c_.min()/c_.max()
            if ratio > best[0]:
                best = (ratio, float(np.mean(c_ < -1e-6*np.max(np.abs(c_)))), Lw*gam, off*gam)
    return dict(I0=res['I0'], S=S, dS=dS, psd_dil=psd_info(M, Gm), psd_hyb=psd_info(Mh, Gm), psd_sL=psd_info(Msl, Gm),
                sweep=sweep, endL_dil=endL, endR_sR=endR, endL_sL=endL_sL, bd_sR=res['times']['sR'][0]['bd'],
                core_dil=bool(np.all(cv_dil[cs] >= -1e-6*np.max(np.abs(cv_dil[cs])))), step=best,
                M=M, Mh=Mh, EL_dil=EL_dil, EL_sL=EL_sL, ER_dil=ER_dil, ER_sR=ER_sR, core_L=core_L)


def ray_job(args):
    K, ang, R, iray = args
    L._lib = H.lib()
    fr = L.Frame(K)
    m, gam, om, AK = H.constants(K)
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    base = (float(fr.Ac[0]), float(fr.Ac[1]))
    pts = []
    for rr in RHO:
        rho = rr*R
        o = H.shot(base, (rho*dA[0], rho*dA[1]), K)
        if not (o[0] == -1 and o[1] == 1):
            continue
        try:
            q = sample(K, base, dA, rho, R, gam)
        except Exception:          # noqa: BLE001
            q = None
        if q is None:
            continue
        q['rr'] = rr
        q['Theta'] = float(o[4])
        pts.append(q)
    return dict(iray=iray, ang=ang, R=R, pts=pts)


def main():
    rayfile, K, outfile = sys.argv[1], float(sys.argv[2]), sys.argv[3]
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    d = dict(np.load(rayfile))
    tag, ang, R, okr = d['tag'], d['ang'], d['R'], d['okr']
    uni = np.where((tag == 0) & okr)[0]
    sel = list(uni[::max(1, len(uni)//60)][:60])
    jobs = [(K, float(ang[i]), float(R[i]), ii) for ii, i in enumerate(sel)]
    t0 = time.time()
    with Pool(procs) as pool:
        out = pool.map(ray_job, jobs, chunksize=1)
    with open(outfile, 'wb') as f:
        pickle.dump(dict(meta=dict(K=K, Tc=float(d['Tc'])), rays=out), f)
    print('K=%g: %d rays, %.0f s' % (K, len(out), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
