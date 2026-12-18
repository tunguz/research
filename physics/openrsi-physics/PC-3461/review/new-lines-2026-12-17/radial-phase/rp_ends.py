"""Radial phase study: the deep end (near the stable curve) on a few rays per level. FLOATING POINT.

Along a ray from c(K) with stable-curve distance R, put u = log(1/(R - r)).  The passage near E_+ predicts
    dTheta/du -> omega/(pi gamma)
for a phase measured in the conformal frame of E_+ (frame 0 of rp_shoot.cpp is exactly conformal there).
In frame 1 (the default phase) the frame at E_+ differs from the conformal one by the diagonal map
diag(1, lambda), lambda = sqrt(10 m)/omega, so the normalized slope S1 = (dTheta/du)/(omega/(pi gamma)) is
predicted to oscillate inside [1/lambda, lambda] (a ripple periodic in the phase) while its average over a
unit of phase tends to 1.

For each level: 16 rays (uniform angles, none within 0.3 rad of the A_dbl direction), 1 - r/R from 1e-2 to
1e-11 at 20 samples per decade, central differences in u with step 0.01, for frames 0 and 1.
Output: OUT/rp_deepend_f<f>.txt
Run:    python3 rp_ends.py SCRATCH OUT F [processes]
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

KS = [0.0001, 0.001, 0.005, 0.01, 0.015, 0.02, 0.025, 0.03, 0.034, 0.037, 0.0384, 0.0395, 0.041, 0.0425,
      0.0433, 0.0436, 0.04375647983, 0.043811564766, 0.043879210867, 0.043893610699]


def ray(args):
    K, ang = args
    L.lib().set_fmid(F)
    fr = L.Frame(K)
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    hi = (float(fr.Ac[0]), float(fr.Ac[1]))
    side = lambda r: int(L.shot(hi, (r*dA[0], r*dA[1]), K, mode=0)[0])
    Rref = float(np.linalg.norm(fr.Xc))
    a, b = 0.0, None
    for j in range(1, 400):
        if side(j*0.04*Rref) != -1:
            b = j*0.04*Rref
            break
        a = j*0.04*Rref
    for _ in range(64):
        c = 0.5*(a + b)
        if c == a or c == b:
            break
        if side(c) == -1:
            a = c
        else:
            b = c
    R = a

    def th(u):
        r = R - math.exp(-u)
        o = L.shot(hi, (r*dA[0], r*dA[1]), K)
        if o[0] == -1 and o[1] == 1:
            return o[19], o[20]
        return np.nan, np.nan
    us = np.arange(math.log(100.0), math.log(1e11), math.log(10)/20)
    out = []
    du = 0.01
    for u in us:
        u_ = u - math.log(R)              # 1 - r/R = exp(-u) / R  ->  shift so that 1 - r/R runs 1e-2 ... 1e-11
        t0 = th(u_)
        tp, tm = th(u_ + du), th(u_ - du)
        s0 = (tp[0] - tm[0])/(2*du)
        s1 = (tp[1] - tm[1])/(2*du)
        out.append((u, t0[0], t0[1], s0, s1))
    return ang, R, np.array(out)


def main():
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    jobs = []
    for K in KS:
        fr = L.Frame(K)
        vd = fr.Xdbl - fr.Xc
        adbl = math.atan2(vd[1], vd[0])
        angs = [a for a in np.linspace(0, 2*math.pi, 20, endpoint=False) + 0.05
                if abs((a - adbl + math.pi) % (2*math.pi) - math.pi) > 0.3][:16]
        jobs += [(K, a) for a in angs]
    with Pool(procs) as pool:
        res = pool.map(ray, jobs, chunksize=2)
    OUT.mkdir(parents=True, exist_ok=True)
    (SCRATCH / 'an').mkdir(exist_ok=True)
    np.savez_compressed(SCRATCH / 'an' / ('deepend_f%.2f.npz' % F), K=np.array([j[0] for j in jobs]),
                        ang=np.array([j[1] for j in jobs]), R=np.array([r[1] for r in res]),
                        data=np.array([r[2] for r in res], dtype=object))
    with open(OUT / ('rp_deepend_f%.2f.txt' % F), 'w') as f:
        f.write('# Deep end, f = %.2f. FLOATING POINT. S = (dTheta/du)/(omega/(pi gamma)), u = log(1/(R - r)).\n' % F)
        f.write('# frame 0 (conformal at E_+): max |S0 - 1| per depth decade (eps = exp(-pi gamma Theta/omega)).\n'
                '# frame 1 (default): min and max of S1 per decade, the predicted band [1/lambda, lambda], and the mean\n'
                '# of S1 over whole units of Theta (should tend to 1).\n')
        for K in KS:
            rows = [r for (k, a), r in zip(jobs, res) if k == K]
            fr = L.Frame(K)
            g, om, m = fr.gam, fr.om, fr.m
            lam = math.sqrt(10*m)/om
            aa = om/(math.pi*g)            # predicted slope dTheta/du
            allr = np.vstack([r[2] for r in rows])
            eps0 = np.exp(-math.pi*g*allr[:, 1]/om)
            f.write('K=%.10g gam=%.3f lambda=%.4f band [%.4f, %.4f]\n' % (K, g, lam, 1/lam, lam))
            for e in range(1, 11):
                lo, hi = 10.0**(-e), 10.0**(-e + 1)
                s = (eps0 >= lo) & (eps0 < hi) & np.isfinite(allr[:, 3]) & np.isfinite(allr[:, 4])
                if s.sum() < 5:
                    continue
                S0 = allr[s, 3]/aa
                S1 = allr[s, 4]/aa
                f.write('   eps [%.0e,%.0e) n=%4d  max|S0-1|=%.2e  S1 in [%.4f, %.4f]\n'
                        % (lo, hi, s.sum(), np.abs(S0 - 1).max(), S1.min(), S1.max()))
            # unit-phase averages of S1 along each ray (trapezoid in Theta1)
            means = []
            for _, _, arr in rows:
                ok = np.isfinite(arr[:, 2]) & np.isfinite(arr[:, 4])
                t1, u = arr[ok, 2], arr[ok, 0]
                if len(t1) < 2 or np.any(np.diff(t1) <= 0):
                    continue
                for k in range(int(math.ceil(t1.min())), int(math.floor(t1.max()))):
                    uu = np.interp([k, k + 1], t1, u)
                    means.append((k, math.exp(-math.pi*g*k/om), 1.0/((uu[1] - uu[0])*aa)))
            means = np.array(means).reshape(-1, 3)
            for e in (3, 5, 7, 9):
                s = (means[:, 1] < 10.0**(-e + 1)) & (means[:, 1] >= 10.0**(-e - 1))
                if s.any():
                    f.write('   unit-phase mean slope, eps ~ 1e-%d: %.4f .. %.4f (n=%d)\n'
                            % (e, means[s, 2].min(), means[s, 2].max(), s.sum()))
    print('wrote', OUT / ('rp_deepend_f%.2f.txt' % F))


if __name__ == '__main__':
    main()
