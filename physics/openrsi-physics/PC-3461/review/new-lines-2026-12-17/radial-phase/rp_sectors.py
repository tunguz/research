"""Radial phase study: minimum normalized margin eta by region and sector. FLOATING POINT.

For each level file (centre c, mid-section fraction F) the minimum of eta (as in rp_analyze.py) over samples at
levels >= N + 1, split into centre (r/R < 0.1), bulk and deep (depth < 1e-3), and into rays more than / less
than 0.3 rad from the direction of A_dbl.
Run:  python3 rp_sectors.py SCRATCH [F]  > rp_sectors.txt
"""
import sys, glob, math, numpy as np
F = float(sys.argv[2]) if len(sys.argv) > 2 else 0.5
COL = dict(rho=0, r=1, th=2, D=3, err=4, d2=5)
def eta_ray(rw, Tc):
    ok = (rw[:, 11] == -1) & (rw[:, 12] == 1) & np.isfinite(rw[:, 2])
    res = ok & (rw[:, 4] <= 0.2*np.abs(rw[:, 3]))
    r, th, D = rw[:, 1], rw[:, 2], rw[:, 3]
    eta = np.full(len(rw), np.nan)
    rr, tt = r[ok], th[ok]
    kmin = int(math.floor(Tc)) + 1
    cross = {}
    for k in range(kmin, int(math.floor(np.nanmax(tt))) + 2):
        s = np.where((tt[:-1] < k) & (tt[1:] >= k))[0]
        if len(s):
            i = s[0]; cross[k] = rr[i] + (k - tt[i])/(tt[i + 1] - tt[i])*(rr[i + 1] - rr[i])
    for i in np.where(res)[0]:
        if th[i] <= Tc: continue
        k = int(math.floor(th[i]))
        lo = 0.0 if k < kmin else cross.get(k, np.nan); hi = cross.get(k + 1, np.nan)
        if np.isfinite(lo) and np.isfinite(hi) and hi > lo: eta[i] = D[i]*(hi - lo)
    return eta
fs = sorted(glob.glob(sys.argv[1] + '/data/rays_K*_c_f%.2f.npz' % F), key=lambda s: float(s.split('_K')[1].split('_')[0]))
print('K        | min eta (levels>=N+1) by region:  centre(rho<.1) | bulk | deep(eps<1e-3)  || far from A_dbl (>0.3rad) / near A_dbl (<0.3rad)')
for f in fs:
    d = np.load(f, allow_pickle=True)
    Tc = float(d['Tc']); N1 = math.floor(Tc) + 1; g = float(d['gam']); om = float(d['om'])
    out = {}
    for i in range(len(d['ang'])):
        rw = d['rows'][i]; rw = rw[np.isfinite(rw[:, 0])]
        eta = eta_ray(rw, Tc)
        da = abs((float(d['ang'][i]) - float(d['adbl']) + math.pi) % (2*math.pi) - math.pi)
        sec = 'near' if da < 0.3 else 'far'
        for k in np.where(np.isfinite(eta) & (rw[:, 2] >= N1))[0]:
            eps = math.exp(-math.pi*g*rw[k, 2]/om)
            reg = 'centre' if rw[k, 0] < 0.1 else ('deep' if eps < 1e-3 else 'bulk')
            key = (sec, reg)
            if key not in out or eta[k] < out[key][0]:
                out[key] = (eta[k], rw[k, 0], rw[k, 2], da)
    s = '%-9.6g' % float(d['K'])
    for sec in ('far', 'near'):
        s += ' |'
        for reg in ('centre', 'bulk', 'deep'):
            v = out.get((sec, reg))
            s += ' %s' % ('%.3f(rho%.3f,Th%.2f)' % v[:3] if v else '-')
    print(s)
