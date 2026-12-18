"""Radial phase study: the part of the region inside the stable curve that lies outside UNIFORM_SHOT's domain.
FLOATING POINT.

UNIFORM_SHOT.md section 3 requires 0 < G < 1 on the middle segment of a shot.  Near the direction of the double
end A_dbl, at small K, some return-side shots inside the stable curve overshoot G = 1 before reaching the cut.
The phase is continued through 1 <= G < 5/4 (rp_shoot.cpp, out[22] = max G) and is undefined beyond.  This
script maps that set on a polar grid about c(K): 161 angles within 0.4 rad of the A_dbl direction, and
r/R in [0.80, 0.9995] (250 values) on each.  It reports the angular and radial extent of {max G >= 1} and of
{undefined}, and their share of the whole region (area fraction, the whole region being estimated from 720
uniform rays).

Output: OUT/rp_hole.txt
Run:    python3 rp_hole.py SCRATCH OUT [processes]
"""
import math
import os
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1]).resolve()
OUT = pathlib.Path(sys.argv[2])
os.environ['RP_SCRATCH'] = str(SCRATCH)
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import rp_lib as L      # noqa: E402

KS = [0.0001, 0.001, 0.003, 0.005, 0.0075, 0.01, 0.015, 0.02, 0.03, 0.04, 0.0436]


def Rray(fr, ang):
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    hi = (float(fr.Ac[0]), float(fr.Ac[1]))
    side = lambda r: int(L.shot(hi, (r*dA[0], r*dA[1]), fr.K, mode=0)[0])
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
    return a, dA, hi


def job(args):
    K, ang = args
    L.lib().set_fmid(0.5)
    fr = L.Frame(K)
    R, dA, hi = Rray(fr, ang)
    rho = np.linspace(0.80, 0.9995, 250)
    G = np.zeros(len(rho))
    st = np.zeros(len(rho))
    th = np.full(len(rho), np.nan)
    for i, q in enumerate(rho):
        o = L.shot(hi, (q*R*dA[0], q*R*dA[1]), K)
        G[i] = o[22]
        st[i] = o[1] if o[0] == -1 else -1
        if o[1] == 1:
            th[i] = o[4]
    return K, ang, R, rho, G, st, th


def rjob(args):
    K, ang = args
    fr = L.Frame(K)
    return Rray(fr, ang)[0]


def main():
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    lines = []
    with Pool(procs) as pool:
        for K in KS:
            fr = L.Frame(K)
            vd = fr.Xdbl - fr.Xc
            adbl = math.atan2(vd[1], vd[0])
            angs = adbl + np.linspace(-0.4, 0.4, 161)
            res = pool.map(job, [(K, a) for a in angs], chunksize=4)
            Rs = pool.map(rjob, [(K, a) for a in np.linspace(0, 2*math.pi, 720, endpoint=False)], chunksize=8)
            area_total = 0.5*np.sum(np.array(Rs)**2)*(2*math.pi/720)
            dal = angs[1] - angs[0]
            a1 = a2 = 0.0
            ang1, ang2, rho1, rho2 = [], [], [], []
            int_in_hole = 0
            for (_, a, R, rho, G, st, th) in res:
                drho = rho[1] - rho[0]
                m1 = (G >= 1) & (st != -1)
                m2 = (st == 0)
                a1 += np.sum(rho[m1]*R*R*drho)*dal
                a2 += np.sum(rho[m2]*R*R*drho)*dal
                if m1.any():
                    ang1.append(a - adbl)
                    rho1 += list(rho[m1])
                if m2.any():
                    ang2.append(a - adbl)
                    rho2 += list(rho[m2])
                # integer levels between consecutive defined samples that both have max G >= 1
                for i in range(len(rho) - 1):
                    if np.isfinite(th[i]) and np.isfinite(th[i + 1]) and G[i] >= 1 and G[i + 1] >= 1:
                        if math.floor(th[i]) != math.floor(th[i + 1]):
                            int_in_hole += 1
            line = ('K=%.6g  {max G >= 1}: area fraction %.2e, angles %s rad from A_dbl, r/R %s;  undefined (max G >= 5/4 '
                    'or G <= 0): area fraction %.2e, angles %s, r/R %s;  integer levels between two max-G>=1 samples: %d'
                    % (K, a1/area_total,
                       '[%.3f, %.3f]' % (min(ang1), max(ang1)) if ang1 else '-',
                       '[%.4f, %.4f]' % (min(rho1), max(rho1)) if rho1 else '-',
                       a2/area_total,
                       '[%.3f, %.3f]' % (min(ang2), max(ang2)) if ang2 else '-',
                       '[%.4f, %.4f]' % (min(rho2), max(rho2)) if rho2 else '-', int_in_hole))
            print(line, flush=True)
            lines.append(line)
    OUT.mkdir(parents=True, exist_ok=True)
    with open(OUT / 'rp_hole.txt', 'w') as f:
        f.write('# Shots inside the stable curve that leave UNIFORM_SHOT\'s domain (G >= 1), near the A_dbl direction.\n'
                '# Polar grid about c(K): 161 angles within 0.4 rad of A_dbl, r/R in [0.80, 0.9995] (250 values). FLOATING POINT.\n')
        f.write('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
