"""Maslov index of fixed-K order circles via the rotation index of (log kappa, U_L). Floating point.

For each ms_K<K>_n<n>.npz (ms_surface.py):
  * acid test of the first variation  du_L + kappa du_R = V dt :
      - along K (tangent e2 from local central differences):  residual / V,
      - along the circle (chords between neighbouring rays, trapezoid in kappa):  residual / |dU_L|;
  * sigma: orientation of the reversal on the circle, from the angle of the right-axis data seen from c(K),
    along the half where kappa > 1 ("main half");
  * rot_main: signed count of vertical tangents (extrema of log kappa) on the main half, c = -sign(x'' y')/2;
  * rot_recon: turning number of the closed polygon  main half + reversal images (-log kappa, U_R);
  * rot_rays: turning number of the plain ray polygon (independent of the reversal; resolved only when
    the hairpin at A_dbl is resolved by the rays, i.e. at low order);
  * spike check: census-ray crossings with kappa < 1 against the reversal images of the main half.
Maslov index of the circle = -2 rot (README section 3; sign depends on conventions).

Run:  python ms_analyze2.py DATA_DIR > maslov_table.txt
"""
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_frames import frames, first_variation_residuals, rotation  # noqa: E402


def analyze(fn):
    z = dict(np.load(fn))
    K = float(z['K']); n = int(z['n']); c = z['c']; t = math.log(K)
    out, A, th = z['out'], z['A'], z['th']
    N = len(th)
    lk = out[:, 16]
    UL = 2*A[:, 0] + A[:, 1]
    with np.errstate(invalid='ignore', divide='ignore'):
        UR = 2*np.log(out[:, 6]) + np.log(out[:, 7])
    kap = np.exp(lk); V = 2*out[:, 17]/3
    res = dict(K=K, n=n, N=N, nrays=int(z['nrays']), maxres=float(z['res'].max()))
    # acid test along K
    if 'h' in z:
        Fs, E1, E2, G = frames(z)
        r1, r2 = first_variation_residuals(Fs, E1, E2)
        res['acidK_med'] = float(np.nanmedian(np.abs(r2)))
        res['acidK_p90'] = float(np.nanpercentile(np.abs(r2), 90))
    # acid test along the circle: chords between neighbouring rays
    dUL = np.diff(np.append(UL, UL[0])); dUR = np.diff(np.append(UR, UR[0]))
    kbar = 0.5*(kap + np.roll(kap, -1))
    rc = (dUL + kbar*dUR)/np.abs(dUL)
    small = (np.abs(lk) < 3) & (np.abs(np.roll(lk, -1)) < 3)
    res['acidC_med'] = float(np.nanmedian(np.abs(rc)))
    res['acidC_med_small'] = float(np.nanmedian(np.abs(rc[small]))) if small.any() else float('nan')
    # main half
    main = lk > 0
    m = main.astype(int)
    starts = np.where((m == 1) & (np.roll(m, 1) == 0))[0]
    if main.all():
        # the whole kappa < 1 half lies between two neighbouring rays: locate that gap by the reversal images
        thp_all = np.arctan2(np.log(out[:, 7]) - c[1], np.log(out[:, 6]) - c[0]) % (2*math.pi)
        tm = float(np.median(thp_all))
        j = int(np.searchsorted(th, tm)) % N
        starts = np.array([j])
        res['gap'] = True
    res['nruns'] = len(starts)
    if len(starts) != 1:
        return res
    order = np.roll(np.arange(N), -starts[0]); order = order[main[order]]
    res['nmain'] = len(order)
    thp = np.arctan2(np.log(out[order, 7]) - c[1], np.log(out[order, 6]) - c[0])
    dtp = np.diff(np.unwrap(thp))
    sig_p, sig_m = int((dtp > 0).sum()), int((dtp < 0).sum())
    sigma = 1 if sig_p > sig_m else -1
    res['sigma'] = sigma; res['sig_counts'] = (sig_p, sig_m)
    # vertical tangents on the main half
    x = lk[order]; y = UL[order]
    dx = np.diff(x); dy = np.diff(y)
    cs = []; amb = 0
    for k in range(len(dx) - 1):
        if dx[k]*dx[k + 1] < 0:
            xpp = -1 if dx[k] > 0 else 1         # max: x'' < 0
            if dy[k]*dy[k + 1] <= 0:
                amb += 1
            ysgn = np.sign(dy[k] + dy[k + 1])
            cs.append(-0.5*xpp*ysgn)
    res['vt_main'] = len(cs); res['vt_amb'] = amb
    res['sum_c_main'] = float(np.sum(cs))
    res['rot_main'] = 2*float(np.sum(cs)) if sigma == 1 else 0.0
    # reconstructed polygon
    xi, yi = -lk[order], UR[order]
    if sigma == -1:
        xi, yi = xi[::-1], yi[::-1]
    X = np.concatenate([x, xi]); Y = np.concatenate([y, yi])
    if np.all(np.isfinite(Y)):
        r, mt = rotation(X, Y)
        res['rot_recon'] = r; res['turn_recon'] = mt
        res['closure'] = float(math.hypot(x[-1] - xi[0], y[-1] - yi[0]))
    r, mt = rotation(lk, UL)
    res['rot_rays'] = r; res['turn_rays'] = mt
    # spike check: kappa<1 crossings vs images; nearest image point in (log kappa, U_L)
    sp = np.where(~main)[0]
    if len(sp) and np.all(np.isfinite(yi)):
        dmin = []
        for j in sp:
            dd = np.hypot(xi - lk[j], (yi - UL[j])*50)
            k = int(np.argmin(dd))
            # distance to the polyline segment k-1..k+1 in U_L at the same log kappa
            best = np.inf
            for a, b in ((k - 1, k), (k, k + 1)):
                if 0 <= a and b < len(xi) and (xi[a] - lk[j])*(xi[b] - lk[j]) <= 0 and xi[a] != xi[b]:
                    w = (lk[j] - xi[a])/(xi[b] - xi[a])
                    best = min(best, abs(yi[a] + w*(yi[b] - yi[a]) - UL[j]))
            dmin.append(best)
        dmin = np.array(dmin)
        res['spike_n'] = len(sp)
        res['spike_dUL_med'] = float(np.median(dmin[np.isfinite(dmin)])) if np.isfinite(dmin).any() else float('nan')
        res['spike_dUL_max'] = float(np.max(dmin[np.isfinite(dmin)])) if np.isfinite(dmin).any() else float('nan')
    res['lk_range'] = (float(lk.min()), float(lk.max()))
    return res


def main():
    d = pathlib.Path(sys.argv[1])
    files = sorted(d.glob('ms_K*_n*.npz'), key=lambda p: (float(p.stem.split('_')[1][1:]), int(p.stem.split('_')[2][1:])))
    print('# K n | rays | sigma (+/- steps) | vert.tangents main (ambiguous) sum_c | rot_main rot_recon(max turn) '
          'rot_rays(max turn) | Maslov=-2rot | acid K med/p90, circle med (|logk|<3) | spike check med/max | '
          'logk range')
    for f in files:
        r = analyze(f)
        if r.get('nruns', 1) != 1 or 'sigma' not in r:
            print('K=%-8g n=%2d  main half not a single run (%s)' % (r['K'], r['n'], r.get('nruns')))
            continue
        rr = r.get('rot_recon', float('nan'))
        print('K=%-8g n=%2d | %3d/%3d | %+d (%d/%d) | %2d (%d) %+.1f | %+.0f %+.2f(%.2f) %+.2f(%.2f) | %+.0f | '
              '%.1e/%.1e %.1e (%.1e) | %.1e/%.1e | [%.2f, %.2f]'
              % (r['K'], r['n'], r['N'], r['nrays'], r['sigma'], r['sig_counts'][0], r['sig_counts'][1],
                 r['vt_main'], r['vt_amb'], r['sum_c_main'], r['rot_main'], rr, r.get('turn_recon', float('nan')),
                 r['rot_rays'], r['turn_rays'], -2*r['rot_main'], r.get('acidK_med', float('nan')),
                 r.get('acidK_p90', float('nan')), r['acidC_med'], r['acidC_med_small'],
                 r.get('spike_dUL_med', float('nan')), r.get('spike_dUL_max', float('nan')),
                 r['lk_range'][0], r['lk_range'][1]), flush=True)


if __name__ == '__main__':
    main()
