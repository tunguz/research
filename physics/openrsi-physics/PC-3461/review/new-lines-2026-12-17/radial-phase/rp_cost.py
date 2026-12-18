"""Radial phase study: box counts for a certified version of dTheta/dr > 0 in the bulk. FLOATING POINT.

Bulk region at level K: r/R in [0.05, 1 - d_deep] on every uniform ray, levels Theta >= Theta_c + 0.05, depth
eps >= EPS_DEEP (deeper points are left to an analytic passage lemma).  Boxes are polar cells in
(rho = r/R, alpha).  A box can certify dTheta/dr > 0 if dTheta/dr changes by less than its own value across the
box; with an interval overestimation factor W (wrapping) the admissible widths are
    w_rho = l_rho/W,  l_rho = (dTheta/dr)/|d2Theta/dr2|/R,      w_alpha = l_alpha/W,  l_alpha = (dTheta/dr)/|d_alpha dTheta/dr|
(d_alpha at fixed rho, by central differences between neighbouring uniform rays).  The number of boxes per
level is the integral of 1/(w_rho w_alpha) over the bulk, summed over the sample cells.  Between consecutive
levels of the grid the relative change of dTheta/dr at matched (alpha, rho) gives the number of K-slabs,
ceil(W |log(D_K2/D_K1)|) at the 99th percentile.  The integration length of a box-shot is s_cut, measured on
a few samples per level.

Output: OUT/rp_cost.txt
Run:    python3 rp_cost.py SCRATCH OUT
"""
import glob
import math
import os
import pathlib
import sys

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1]).resolve()
OUT = pathlib.Path(sys.argv[2])
os.environ['RP_SCRATCH'] = str(SCRATCH)
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import rp_lib as L      # noqa: E402

W = 4.0
EPS_DEEP = 1e-3


def main():
    files = sorted(glob.glob(str(SCRATCH / 'data' / 'rays_K*_c_f0.50.npz')),
                   key=lambda s: float(s.split('_K')[1].split('_')[0]))
    lines = []
    prev = None
    tot = 0.0
    for fn in files:
        d = np.load(fn, allow_pickle=True)
        K = float(d['K'])
        g, om = float(d['gam']), float(d['om'])
        Tc = float(d['Tc'])
        uni = np.where(d['tag'] == 0)[0]
        rows = d['rows'][uni]
        R = d['R'][uni]
        na = len(uni)
        dal = 2*math.pi/na
        # common rho grid: first 103 samples are the same on every ray (12 log + 91 linear)
        nj = 103
        rho = rows[0, :nj, 0]
        D = rows[:, :nj, 3]
        d2 = rows[:, :nj, 5]
        th = rows[:, :nj, 2]
        err = rows[:, :nj, 4]
        eps = np.exp(-math.pi*g*th/om)
        ok = (rho[None, :] >= 0.05) & (th >= Tc + 0.05) & (eps >= EPS_DEEP) & (err <= 0.2*np.abs(D)) & (D > 0)
        lrho = np.abs(D/d2)/R[:, None]
        dDa = (np.roll(D, -1, axis=0) - np.roll(D, 1, axis=0))/(2*dal)
        lal = np.abs(D/dDa)
        drho = np.gradient(rho)
        cells = (drho[None, :]*dal)/((np.minimum(lrho, 1.0)/W)*(np.minimum(lal, 2*math.pi)/W))
        nbox = float(np.sum(np.where(ok, cells, 0.0)))
        # deep part of the ray between rho = 0.95 and depth EPS_DEEP (log-spaced samples beyond index nj)
        nb_deep = 0.0
        for i in range(na):
            rw = rows[i]
            rw = rw[np.isfinite(rw[:, 0])]
            q = rw[nj:]
            q = q[(np.exp(-math.pi*g*q[:, 2]/om) >= EPS_DEEP) & (q[:, 4] <= 0.2*np.abs(q[:, 3])) & (q[:, 3] > 0)]
            if len(q) > 1:
                lr = np.abs(q[:, 3]/q[:, 5])/R[i]
                nb_deep += float(np.trapezoid(W/np.maximum(lr, 1e-15), q[:, 0]))*(W/np.median(lal[i][ok[i]]) if ok[i].any() else W)*dal
        # integration length: s_cut at the deepest bulk sample of 8 rays
        L.lib().set_fmid(0.5)
        fr = L.Frame(K)
        scut = []
        for i in range(0, na, max(1, na//8)):
            rw = rows[i]
            rw = rw[np.isfinite(rw[:, 0])]
            q = rw[np.exp(-math.pi*g*rw[:, 2]/om) >= EPS_DEEP]
            if len(q) == 0:
                continue
            r = q[-1, 1]
            e = np.array([math.cos(d['ang'][uni[i]]), math.sin(d['ang'][uni[i]])])
            dA = fr.dirA(e)
            o = L.shot((float(fr.Ac[0]), float(fr.Ac[1])), (r*dA[0], r*dA[1]), K)
            scut.append(o[8])
        slab = np.nan
        if prev is not None and prev[1].shape == D.shape:
            m = ok & prev[2] & (prev[1] > 0)
            if m.any():
                ch = np.abs(np.log(D[m]/prev[1][m]))
                slab = math.ceil(W*np.percentile(ch, 99))
        prev = (K, D, ok)
        tot += nbox + nb_deep
        lines.append('K=%.10g gam=%.3f boxes(bulk, rho<=0.95)=%.3g boxes(0.95<rho, eps>=%.0e)=%.3g  l_rho p1/p50=%.2g/%.2g '
                     'l_alpha p1/p50=%.2g/%.2g  s_cut(max over 8 rays at depth %.0e)=%.0f  K-slabs to previous level=%s'
                     % (K, g, nbox, EPS_DEEP, nb_deep, np.percentile(lrho[ok], 1), np.percentile(lrho[ok], 50),
                        np.percentile(lal[ok], 1), np.percentile(lal[ok], 50), EPS_DEEP, max(scut) if scut else np.nan,
                        slab))
        print(lines[-1], flush=True)
    with open(OUT / 'rp_cost.txt', 'w') as f:
        f.write('# Box counts for certifying dTheta/dr > 0 in the bulk (W = %.0f, depth >= %.0e, rho >= 0.05). '
                'FLOATING POINT estimate.\n' % (W, EPS_DEEP))
        f.write('\n'.join(lines) + '\n')
        f.write('sum over the %d levels of boxes per level: %.3g\n' % (len(lines), tot))


if __name__ == '__main__':
    main()
