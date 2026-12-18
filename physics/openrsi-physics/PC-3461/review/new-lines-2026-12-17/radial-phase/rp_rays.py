"""Radial phase study, pass 1: the phase Theta and its radial derivative along rays from a centre, at one K.

FLOATING POINT (double precision; see rp_shoot.cpp for the phase definition).

For the level K:
  * the centre c(K) (axis data of the constant profile G = m_-) and the local quadratic model of Theta there
    (gradient and Hessian by central differences in the scaled frame);
  * the minimiser c*(K) of Theta (Newton on the finite-difference gradient), used as an alternative centre;
  * for every ray (uniform angles in the scaled frame, plus extra rays clustered on the direction of the
    double end A_dbl):
      - R = distance (scaled) from the centre to the stable curve (first change of the witness side,
        then 60 bisections), and a check that the ray does not re-enter the return side beyond R;
      - Theta (frame 1), I (UNIFORM_SHOT), ThetaR (raw angles), Theta in frames 0 and 2, and diagnostics
        at about 150-170 samples r/R in (0, 1):
        log-spaced near the centre, linear in the bulk, log-spaced in 1 - r/R down to depth ~1e-9;
      - dTheta/dr by central differences with steps h and h/2 and Richardson extrapolation
        (error estimate |D_h - D_h/2|), and d2Theta/dr2;
      - every integer level n + 1 (orders with depth >= EPSI = 1e-6; 1e-4 for the centre c* and for f != 1/2)
        located by regula falsi, with dTheta/dr there.

Columns of rows[ray, sample, :]: 0 r/R, 1 r (scaled), 2 Theta (frame 1), 3 dTheta/dr (Richardson), 4 its error
estimate, 5 d2Theta/dr2, 6 I (UNIFORM_SHOT), 7 ThetaR, 8 I_mid (Experiment 1), 9 c^2 of frame 0 at s_m, 10 sign
changes of r, 11 side, 12 status, 13 r(s_m), 14 G(s_m), 15 Theta in frame 0, 16 Theta in frame 2.
Columns of ints[k, :]: 0 ray index, 1 level n + 1, 2 r, 3 r/R, 4 dTheta/dr, 5 error estimate, 6 number of
sample brackets of that level on the ray (1 = single crossing).

The mid-section fraction f (rp_shoot.cpp, FMID) is an argument; f = 0.5 is the reflection-symmetric phase.

Output: SCRATCH/data/rays_K<K>_<centre>_f<f>.npz
Run:    python3 rp_rays.py SCRATCH K NRAYS NEXTRA CENTRE(c|cstar) F [processes]
"""
import math
import os
import pathlib
import sys
import time
from multiprocessing import Pool

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1]).resolve()
os.environ['RP_SCRATCH'] = str(SCRATCH)
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import rp_lib as L          # noqa: E402

EPS_STOP = 1e-9      # deepest depth sampled
EPSI = 1e-6          # integer levels refined down to this depth (1e-4 for the centre c* and for f != 1/2)


def theta_at(K, base_hi, dA, r):
    o = L.shot(base_hi, (r*dA[0], r*dA[1]), K, mode=1)
    if o[0] == -1 and o[1] == 1:
        return float(o[4]), o
    return float('nan'), o


def deriv(K, base_hi, dA, r, h):
    f = lambda x: theta_at(K, base_hi, dA, x)[0]
    p1, m1 = f(r + h), f(r - h)
    p2, m2 = f(r + h/2), f(r - h/2)
    D1 = (p1 - m1)/(2*h)
    D2 = (p2 - m2)/h
    return (4*D2 - D1)/3, abs(D2 - D1), (p1, m1, p2, m2)


def ray_job(args):
    K, ang, base, Rref, tag, epsi = args
    fr = L.Frame(K)
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    base_hi = (float(base[0]), float(base[1]))
    side = lambda r: int(L.shot(base_hi, (r*dA[0], r*dA[1]), K, mode=0)[0])
    # ---------------------------------------------------------------- stable curve along the ray
    step = 0.04*Rref
    r_in, r_out, s_out = 0.0, None, None
    for j in range(1, 400):
        s = side(j*step)
        if s != -1:
            r_out, s_out = j*step, s
            break
        r_in = j*step
    if r_out is None:
        return dict(tag=tag, ang=ang, ok=False)
    a, b = r_in, r_out
    for _ in range(64):
        c = 0.5*(a + b)
        if c == a or c == b:
            break
        if side(c) == -1:
            a = c
        else:
            b = c
    R = a
    beyond = [side(R*(1 + t)) for t in (1e-3, 1e-2, 0.03, 0.1, 0.3, 1.0)]
    # ---------------------------------------------------------------- samples
    g, om = fr.gam, fr.om
    th_stop = om/(math.pi*g)*math.log(1/EPS_STOP)
    rho = np.concatenate([10**np.linspace(-4, math.log10(0.05), 12, endpoint=False),
                          np.linspace(0.05, 0.95, 91)])
    deep = 1 - 10**(-np.arange(math.log10(20) + 0.25, 13.0, 0.25))
    rows = []
    for rr in list(rho) + list(deep):
        r = rr*R
        if R - r < 2e-14*max(1.0, R):
            break
        th, o = theta_at(K, base_hi, dA, r)
        h = 1e-2*min(r, R - r, 0.05*R)
        D, err, (p1, m1, p2, m2) = deriv(K, base_hi, dA, r, h)
        d2 = (p1 + m1 - 2*th)/h**2
        rows.append([rr, r, th, D, err, d2, o[2], o[5], o[14], o[12], o[13], o[0], o[1], o[10], o[11],
                     o[19], o[21]])
        if rr > 0.95 and th > th_stop:
            break
    rows = np.array(rows)
    # ---------------------------------------------------------------- integer levels
    th = rows[:, 2]
    rr_ = rows[:, 1]
    good = np.isfinite(th)
    ints = []
    nmax = int(math.floor(om/(math.pi*g)*math.log(1/epsi))) + 1
    lo_int = int(math.floor(np.nanmin(th))) + 1 if good.any() else 0
    for lev in range(max(lo_int, 1), nmax + 1):
        # brackets from the samples (and the centre)
        sgn = np.sign(th - lev)
        idx = [i for i in range(len(th) - 1) if good[i] and good[i + 1] and sgn[i] != sgn[i + 1]]
        for i in idx:
            a, b = rr_[i], rr_[i + 1]
            fa, fb = th[i] - lev, th[i + 1] - lev
            side_flag = 0
            for it in range(60):
                c = b - fb*(b - a)/(fb - fa)
                if not (min(a, b) < c < max(a, b)):
                    c = 0.5*(a + b)
                fc = theta_at(K, base_hi, dA, c)[0] - lev
                if not np.isfinite(fc):
                    break
                if abs(fc) < 1e-12 or abs(b - a) < 1e-13*max(R, 1e-300):
                    a = b = c
                    break
                if np.sign(fc) == np.sign(fb):
                    b, fb = c, fc
                    if side_flag == -1:
                        fa *= 0.5
                    side_flag = -1
                else:
                    a, fa = c, fc
                    if side_flag == 1:
                        fb *= 0.5
                    side_flag = 1
            rc = 0.5*(a + b)
            h = 1e-2*min(rc, R - rc, 0.05*R)
            D, err, _ = deriv(K, base_hi, dA, rc, h)
            ints.append([lev, rc, rc/R, D, err, len(idx)])
    return dict(tag=tag, ang=ang, ok=True, R=R, s_out=s_out, beyond=np.array(beyond), rows=rows,
                ints=np.array(ints) if ints else np.zeros((0, 6)))


def local_model(fr, X0, hstep=1e-3, oncentre=False):
    """Theta, gradient and Hessian at the scaled point X0 by central differences (scaled units)."""
    def f(X):
        A = fr.Ahom + fr.J @ X
        o = L.shot((float(A[0]), float(A[1])), (0.0, 0.0), fr.K, mode=1)
        return o[4] if (o[0] == -1 and o[1] == 1) else np.nan
    e1, e2 = np.array([1.0, 0]), np.array([0, 1.0])
    h = hstep
    fpp = {}
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            fpp[i, j] = f(X0 + h*(i*e1 + j*e2))
    if not np.isfinite(fpp[0, 0]) or oncentre:
        # the centre itself is on the affine locus (d0 = 0): average two points off it
        fpp[0, 0] = 0.5*(f(X0 + 1e-7*e1) + f(X0 - 1e-7*e1))
    gx = (fpp[1, 0] - fpp[-1, 0])/(2*h)
    gy = (fpp[0, 1] - fpp[0, -1])/(2*h)
    hxx = (fpp[1, 0] + fpp[-1, 0] - 2*fpp[0, 0])/h**2
    hyy = (fpp[0, 1] + fpp[0, -1] - 2*fpp[0, 0])/h**2
    hxy = (fpp[1, 1] - fpp[1, -1] - fpp[-1, 1] + fpp[-1, -1])/(4*h**2)
    return fpp[0, 0], np.array([gx, gy]), np.array([[hxx, hxy], [hxy, hyy]])


def find_min(fr, X0):
    X = X0.copy()
    hist = []
    for it in range(12):
        T0, gr, H = local_model(fr, X, 1e-3 if it < 4 else 2e-4)
        hist.append((X.copy(), T0, gr.copy(), H.copy()))
        dX = -np.linalg.solve(H, gr)
        X = X + dX
        if np.linalg.norm(dX) < 1e-9:
            break
    T0, gr, H = local_model(fr, X, 2e-4)
    return X, T0, gr, H, hist


def init_worker(f):
    L.lib().set_fmid(f)


def main():
    K = float(sys.argv[2])
    nrays = int(sys.argv[3])
    nextra = int(sys.argv[4])
    centre = sys.argv[5]
    fmid = float(sys.argv[6])
    procs = int(sys.argv[7]) if len(sys.argv) > 7 else 3
    init_worker(fmid)
    out = SCRATCH / 'data' / ('rays_K%.10g_%s_f%.2f.npz' % (K, centre, fmid))
    if out.exists():
        print('exists', out)
        return
    t0 = time.time()
    fr = L.Frame(K)
    Tc, gc, Hc = local_model(fr, fr.Xc, oncentre=True)
    Xs, Ts, gs, Hs, hist = find_min(fr, fr.Xc)
    Xcen = fr.Xc if centre == 'c' else Xs
    Acen = fr.Ahom + fr.J @ Xcen
    if centre == 'c':
        Acen = fr.Ac
    Rref = float(np.linalg.norm(Xcen - fr.Xhom))
    vd = fr.Xdbl - Xcen
    adbl = math.atan2(vd[1], vd[0])
    angs = list(np.linspace(0, 2*math.pi, nrays, endpoint=False) + 0.5*2*math.pi/nrays*0.37)
    tags = [0]*nrays
    if nextra:
        dd = np.concatenate([-np.geomspace(0.25, 1e-4, nextra//2), np.geomspace(1e-4, 0.25, nextra - nextra//2)])
        angs += list(adbl + dd)
        tags += [1]*nextra
    epsi = EPSI if (centre == 'c' and abs(fmid - 0.5) < 1e-12) else 1e-4
    jobs = [(K, a, (float(Acen[0]), float(Acen[1])), Rref, t, epsi) for a, t in zip(angs, tags)]
    with Pool(procs, initializer=init_worker, initargs=(fmid,)) as pool:
        res = pool.map(ray_job, jobs, chunksize=1)
    ok = [r for r in res if r['ok']]
    maxlen = max(len(r['rows']) for r in ok)
    ncol = ok[0]['rows'].shape[1]
    rows = np.full((len(res), maxlen, ncol), np.nan)
    ints = []
    for i, r in enumerate(res):
        if r['ok']:
            rows[i, :len(r['rows'])] = r['rows']
            for q in r['ints']:
                ints.append([i] + list(q))
    np.savez_compressed(out, K=K, centre=centre, fmid=fmid, m=fr.m, gam=fr.gam, om=fr.om, mlow=fr.mlow, J=fr.J,
                        Xc=fr.Xc, Xcen=Xcen, Xdbl=fr.Xdbl, adbl=adbl, Rref=Rref,
                        Tc=Tc, gc=gc, Hc=Hc, Xs=Xs, Ts=Ts, gs=gs, Hs=Hs,
                        ang=np.array([r['ang'] for r in res]), tag=np.array([r['tag'] for r in res]),
                        okr=np.array([r['ok'] for r in res]),
                        R=np.array([r.get('R', np.nan) for r in res]),
                        s_out=np.array([r.get('s_out', 0) for r in res]),
                        beyond=np.array([r['beyond'] if r['ok'] else np.zeros(6) for r in res]),
                        rows=rows, ints=np.array(ints) if ints else np.zeros((0, 7)))
    print('K=%.10g %s: %d rays (%d ok), %.0f s; Theta_c=%.6f |grad_c|=%.3e; Theta_min=%.6f at %s'
          % (K, centre, len(res), len(ok), time.time() - t0, Tc, np.linalg.norm(gc), Ts, Xs), flush=True)


if __name__ == '__main__':
    main()
