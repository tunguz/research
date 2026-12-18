"""Radial phase study: survey of the mid-section fraction f. FLOATING POINT.

72 uniform rays from c(K); on each, 400 linear samples in r/R from 0.002 to 0.995 and 60 log-spaced samples
in 1 - r/R from 5e-3 to 1e-9; Theta in frame 1 for f = 0.5, 0.3, 0.4, 0.45, 0.55, 0.6, 0.7.  Reported per f:
the number of rays on which Theta decreases between consecutive samples at a level more than 0.02 above its
value at the centre (for that f), the number of such intervals, and the steepest decrease dTheta/d(r/R).
Run:  RP_SCRATCH=SCRATCH python3 rp_survey.py K1,K2,... NRAYS  > rp_survey.txt
"""
import sys, math, os, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
os.environ.setdefault('RP_SCRATCH', '.')
import numpy as np
from multiprocessing import Pool
import rp_lib as L

FM = [0.5, 0.3, 0.4, 0.45, 0.55, 0.6, 0.7]

def ray(args):
    K, ang = args
    fr = L.Frame(K)
    e = np.array([math.cos(ang), math.sin(ang)]); dA = fr.dirA(e)
    hi = (float(fr.Ac[0]), float(fr.Ac[1]))
    side = lambda r: int(L.shot(hi, (r*dA[0], r*dA[1]), K, mode=0)[0])
    Rref = np.linalg.norm(fr.Xc)
    a, b = 0.0, None
    for j in range(1, 400):
        if side(j*0.04*Rref) != -1:
            b = j*0.04*Rref; break
        a = j*0.04*Rref
    for _ in range(60):
        c = 0.5*(a + b)
        if side(c) == -1: a = c
        else: b = c
    R = a
    rhos = np.concatenate([np.linspace(0.002, 0.995, 400), 1 - np.geomspace(5e-3, 1e-9, 60)])
    out = np.full((len(rhos), 5 + len(FM) + 1), np.nan)
    for k, fm in enumerate(FM):
        L.lib().set_fmid(fm)
        for i, rho in enumerate(rhos):
            o = L.shot(hi, (rho*R*dA[0], rho*R*dA[1]), K)
            if o[0] != -1 or o[1] != 1: continue
            if k == 0:
                out[i, 0] = rho; out[i, 1:5] = [o[19], o[20], o[21], o[5]]; out[i, 5] = o[12]
            else:
                out[i, 5 + k] = o[20]
    L.lib().set_fmid(0.5)
    return ang, R, out

def centre_values(K):
    fr = L.Frame(K)
    vals = []
    for fm in FM:
        L.lib().set_fmid(fm)
        o1 = L.shot((float(fr.Ac[0]), float(fr.Ac[1])), (1e-8, 0.0), K)
        o2 = L.shot((float(fr.Ac[0]), float(fr.Ac[1])), (-1e-8, 0.0), K)
        vals.append([0.5*(o1[j] + o2[j]) for j in (19, 20, 21, 5)])
    L.lib().set_fmid(0.5)
    return vals

if __name__ == '__main__':
    Ks = [float(x) for x in sys.argv[1].split(',')]
    nr = int(sys.argv[2])
    names = ['f%.2f' % f for f in FM]
    cols = [2] + [5 + k for k in range(1, len(FM))]
    with Pool(3) as pool:
        for K in Ks:
            cv = centre_values(K)
            tc = {2: cv[0][1]}
            for k in range(1, len(FM)): tc[5 + k] = cv[k][1]
            res = pool.map(ray, [(K, a) for a in np.linspace(0, 2*math.pi, nr, endpoint=False) + 0.013])
            line = []
            for nm, c in zip(names, cols):
                nrays, nint, worst = 0, 0, 0.0
                for ang, R, out in res:
                    th = out[:, c]; rho = out[:, 0]
                    ok = np.isfinite(th) & np.isfinite(rho)
                    th, rho = th[ok], rho[ok]
                    d = np.diff(th)
                    sel = (th[:-1] > tc[c] + 0.02) & (d < 0)
                    if sel.any():
                        nrays += 1; nint += sel.sum()
                        worst = min(worst, (d[sel]/np.diff(rho)[sel]).min())
                line.append('%s: %d rays, %d int, worst dTh/drho %.3g' % (nm, nrays, nint, worst))
            print('K=%g Theta_c(f.5 pruefer)=%.4f | ' % (K, tc[2]) + ' | '.join(line), flush=True)
