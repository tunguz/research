"""Radial phase study: adaptive re-sampling of the rays that the fixed samples do not resolve. FLOATING POINT.

The fixed samples of rp_rays.py cannot resolve the rays that pass close to the double end A_dbl, where the
order sets of the interior slope range accumulate at one point and Theta jumps by many units between
consecutive samples; there the finite-difference derivative is meaningless (its error estimate exceeds it).
This pass takes every ray of a level file that belongs to the cluster aimed at A_dbl (60 rays within
0.25 rad), or has a sample with dTheta/dr <= 0 above Theta_c, or an error estimate above 20 % of dTheta/dr, at
depth >= 1e-6, and re-samples it by midpoint insertion until consecutive samples differ by at most 0.25 in
Theta (or are closer than the input precision, 5e-16 relative to |A|; at most 1500 extra shots per ray),
at depth >= 1e-6.  Monotonicity is then tested on the refined sequence itself (no derivatives):
  * decreases: consecutive pairs with Theta decreasing by more than 1e-9 at levels above Theta_c;
  * integer levels: the number of sign changes of Theta - (n + 1) along the refined ray (1 = single crossing);
  * unresolved: pairs at the precision limit that still differ by more than 0.1.

Output: OUT/rp_dbl_f<f>.txt
Run:    python3 rp_dbl.py SCRATCH OUT F [processes] [Kmax]
"""
import glob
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

DTH = 0.25
MAXSHOTS = 1500
EPSR = 1e-6          # refine only at depth >= EPSR


def refine(args):
    K, ang, R, rho0, th0, Tc, base, thmax = args
    L.lib().set_fmid(F)
    fr = L.Frame(K)
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    hi = (float(base[0]), float(base[1]))
    floor = 5e-16*max(abs(base[0]), abs(base[1]), 1.0)/np.linalg.norm(dA)/R    # in r/R units

    def th(rho):
        r = rho*R
        o = L.shot(hi, (r*dA[0], r*dA[1]), K)
        return o[4] if (o[0] == -1 and o[1] == 1) else np.nan
    pts = sorted(zip(list(rho0), list(th0)))
    pts = [p for p in pts if np.isfinite(p[1])]
    shots = 0
    changed = True
    while changed and shots < MAXSHOTS:
        changed = False
        new = [pts[0]]
        for (a, ta), (b, tb) in zip(pts[:-1], pts[1:]):
            if abs(tb - ta) > DTH and (b - a) > 2*floor and shots < MAXSHOTS and min(ta, tb) < thmax:
                m = 0.5*(a + b)
                tm = th(m)
                shots += 1
                if np.isfinite(tm):
                    new.append((m, tm))
                    changed = True
            new.append((b, tb))
        pts = new
    rho = np.array([p[0] for p in pts])
    t = np.array([p[1] for p in pts])
    d = np.diff(t)
    inr = (t[:-1] < thmax) & (t[1:] < thmax)
    dec = int(np.sum((d < -1e-9) & (t[:-1] > Tc) & (t[1:] > Tc) & inr))
    worst = float(d[(t[:-1] > Tc)].min()) if np.any(t[:-1] > Tc) else 0.0
    unres = int(np.sum((np.abs(d) > DTH) & (np.diff(rho) <= 2*floor) & inr))
    capped = shots >= MAXSHOTS
    multi = []
    for lev in range(int(math.floor(Tc)) + 1, int(math.floor(min(np.nanmax(t), thmax))) + 1):
        sg = np.sign(t - lev)
        nc = int(np.sum(sg[:-1] != sg[1:]))
        if nc != 1:
            multi.append((lev, nc))
    return ang, len(rho), shots, dec, worst, unres, capped, multi, float(np.nanmax(t))


def main():
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    kmax = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
    files = sorted(glob.glob(str(SCRATCH / 'data' / ('rays_K*_c_f%.2f.npz' % F))), key=lambda s: float(s.split('_K')[1].split('_')[0]))
    files = [fn for fn in files if float(fn.split('_K')[1].split('_')[0]) <= kmax]
    OUT.mkdir(parents=True, exist_ok=True)
    lines = []
    for fn in files:
        d = np.load(fn, allow_pickle=True)
        K = float(d['K'])
        Tc = float(d['Tc'])
        fr = L.Frame(K)
        jobs = []
        for i in range(len(d['ang'])):
            rw = d['rows'][i]
            rw = rw[np.isfinite(rw[:, 0])]
            if len(rw) == 0:
                continue
            da = abs((float(d['ang'][i]) - float(d['adbl']) + math.pi) % (2*math.pi) - math.pi)
            D, err, th = rw[:, 3], rw[:, 4], rw[:, 2]
            thmax = fr.om/(math.pi*fr.gam)*math.log(1/EPSR)
            sh = th < thmax
            flag = (int(d['tag'][i]) == 1) or np.any((D <= 0) & (th > Tc) & sh) or np.any((err > 0.2*np.abs(D)) & sh)
            if flag:
                jobs.append((K, float(d['ang'][i]), float(d['R'][i]), rw[:, 0], th, Tc, tuple(fr.Ac), thmax))
        with Pool(procs) as pool:
            res = pool.map(refine, jobs, chunksize=1)
        nd = sum(1 for r in res if r[3] > 0)
        nm = sum(1 for r in res if r[7])
        nu = sum(1 for r in res if r[5] > 0)
        nc = sum(1 for r in res if r[6])
        lines.append('K=%.10g Tc=%.5f rays re-sampled=%d (shots %d), rays with a decrease above Tc=%d, rays with an '
                     'integer level crossed != 1 times=%d, rays with unresolved jumps at the precision limit=%d, '
                     'capped=%d, deepest Theta reached %.1f'
                     % (K, Tc, len(res), sum(r[2] for r in res), nd, nm, nu, nc,
                        max((r[8] for r in res), default=np.nan)))
        for r in res:
            if r[3] > 0 or r[7]:
                lines.append('    ang=%.6f samples=%d decreases=%d worst dTheta=%.3e multi=%s'
                             % (r[0], r[1], r[3], r[4], r[7][:6]))
        print(lines[-1] if not (nd or nm) else '\n'.join(lines[-(1 + nd + nm):]), flush=True)
    with open(OUT / ('rp_dbl_f%.2f.txt' % F), 'w') as f:
        f.write('# Adaptive re-sampling of unresolved rays (A_dbl stretch), f = %.2f. FLOATING POINT.\n' % F)
        f.write('# See the docstring of rp_dbl.py. Resolution: consecutive samples differ by <= %.2f in Theta.\n' % DTH)
        f.write('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
