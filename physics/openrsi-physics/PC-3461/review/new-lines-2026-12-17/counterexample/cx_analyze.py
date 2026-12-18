"""Analysis of the ray census (cx_census.py output). Floating point.

For each level K (file SCRATCH/census/K*.npz) it reports
  * star shape: number of rays whose return side is not one interval from c(K);
  * coverage: the deepest order reached on every ray (It at the deepest sample, minimum over rays);
  * decreasing runs of It along rays where It >= 1, with their distance to the nearest integer level
    (a run whose It-range contains an integer is a double crossing of that order set);
  * for every order n present, the number of crossings of It = n+1 on each ray (must be exactly 1),
    and the number of affine marks (sign changes of d0 = G''(0)) along the closed order-n curve
    assembled from the crossings, compared with the expected 2 (K < K_n) or 0 (K > K_n);
  * discrete critical points of It >= 1 on the base (ray, sample) grid: local minima, maxima and saddles
    (>= 4 sign changes of It - It(node) around the 8-neighbour ring).

Run:  python cx_analyze.py SCRATCH [out.txt]
"""
import glob
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

ZC = 0.25          # (not used)
NMIN = 4
UCUT = 11.0        # ignore samples with distance to the stable curve below 10^-UCUT rho_s (precision floor)


def Kfun(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def resonance(n):
    l = n + 3
    b = 10.0/(3*l*(l + 1) - 8)
    return Kfun((1 - b)/3)


def analyze(path):
    z = np.load(path)
    K = float(z['K'])
    ok = z['ok']
    out = z['out']
    dist = z['dist']
    rho_s = z['rho_s']
    th = z['theta']
    nr = len(th)
    frac = 1 - dist/rho_s[:, None]                 # rho / rho_s
    It = np.where(out[:, :, 1] == 2, out[:, :, 3], np.nan)
    # samples closer to the stable curve than 10^-UCUT rho_s are at the precision floor of the shooter
    # (spurious double crossings appear there at K >= 0.035); they are ignored
    It = np.where(dist >= 10.0**(-UCUT)*rho_s[:, None], It, np.nan)
    d0 = out[:, :, 4]
    rep = dict(K=K, nrays=nr, ok=int(ok.sum()), nonstar=int((z['ntrans'] != 1).sum()))
    rep['failed_samples'] = int((~np.isnan(dist) & (out[:, :, 1] != 2)).sum())
    rep['chk_max'] = float(np.nanmax(out[:, :, 10]))
    # coverage
    last = np.array([It[i][~np.isnan(It[i])][-1] if np.any(~np.isnan(It[i])) else np.nan for i in range(nr)])
    rep['It_deep_min'] = float(np.nanmin(last))
    rep['nmax'] = int(math.floor(np.nanmin(last))) - 1
    rep['It_min_grid'] = float(np.nanmin(It))
    nmax_cov = int(math.floor(np.nanmax(last))) - 1
    # radial monotonicity: decreasing runs of It along each ray (all samples, increasing rho)
    outer = frac >= ZC
    runs = []                                   # (margin to nearest integer, It_lo, It_hi, theta, frac)
    nonmono_rays = 0
    for i in range(nr):
        v = It[i]
        good = ~np.isnan(v)
        vv, ff = v[good], frac[i][good]
        k = 0
        had = False
        while k < len(vv) - 1:
            if vv[k + 1] < vv[k]:
                k1 = k
                while k < len(vv) - 1 and vv[k + 1] < vv[k]:
                    k += 1
                lo_, hi_ = vv[k], vv[k1]
                if hi_ >= 1.0 and hi_ < nmax_cov + 1:   # orders 0 .. covered depth (deeper samples are at the precision floor)
                    had = True
                    # distance from [lo_, hi_] to the nearest integer (0 if it contains one)
                    nearest = min(abs(lo_ - round(lo_)), abs(hi_ - round(hi_)))
                    margin = 0.0 if math.floor(lo_) != math.floor(hi_) else nearest
                    runs.append((margin, lo_, hi_, float(th[i]), float(ff[k1])))
            else:
                k += 1
        nonmono_rays += had
    rep['nonmono_rays'] = nonmono_rays
    rep['nruns'] = len(runs)
    runs.sort()
    rep['worst_runs'] = runs[:3]
    rep['runs_ge4'] = [r for r in runs if r[2] >= NMIN + 1][:3]
    rep['worst_dec'] = None
    rep['min_rel_increase'] = np.nan
    # integer levels: every order present up to the deepest level reached on SOME ray
    nhi = int(math.floor(np.nanmax(last))) - 1
    rep['nmax_any'] = nhi
    lev = {}
    slopes = []
    for n in range(0, nhi + 1):
        L = n + 1
        if L <= rep['It_min_grid']:
            continue                           # order absent at this level (K above its peak, or below the grid minimum)
        cnt = np.zeros(nr, dtype=int)
        unreached = np.zeros(nr, dtype=bool)
        pts = []
        dsg = []
        for i in range(nr):
            v = It[i] - L
            good = ~np.isnan(v)
            vv = v[good]
            if len(vv) == 0 or vv[-1] < 0:
                unreached[i] = True      # the ray's deepest sample is still below this level (tongue at A_dbl)
            s = np.sign(vv)
            ch = np.where(s[1:]*s[:-1] < 0)[0]
            cnt[i] = len(ch)
            if len(ch) >= 1:
                k = ch[0]
                idx = np.where(good)[0]
                k0, k1 = idx[k], idx[k + 1]
                w = vv[k]/(vv[k] - vv[k + 1])
                if n >= NMIN:
                    # transversality of the crossing: dIt/du, u = -log10(distance to the boundary / rho_s)
                    du = math.log10(dist[i, k0]/dist[i, k1])
                    slopes.append((float((vv[k + 1] - vv[k])/du), n, float(th[i]), float(frac[i, k0])))
                dd = d0[i, k0] + w*(d0[i, k1] - d0[i, k0])
                dsg.append(dd)
        dsg = np.array(dsg)
        full_circle = (th.max() - th.min()) > 6.2
        nmarks = int(np.sum(np.sign(dsg) != np.sign(np.roll(dsg, 1)))) if (len(dsg) == nr and full_circle) else -1
        lev[n] = dict(c0=int(((cnt == 0) & ~unreached).sum()), c1=int((cnt == 1).sum()), c2p=int((cnt >= 2).sum()),
                      unreached=int(unreached.sum()), marks=nmarks, expected=2 if K < resonance(n) else 0)
    rep['levels'] = lev
    if slopes:
        sl = np.array([x[0] for x in slopes])
        j = int(np.argmin(sl))
        rep['least_transverse'] = (float(sl[j]), float(np.median(sl))) + slopes[j][1:]
    else:
        rep['least_transverse'] = None
    # discrete critical points on the base grid (interior samples only)
    base = z['base'] if 'base' in z.files else ~np.isnan(dist)
    nb = int(base[np.argmax(ok)].sum())
    Ib = np.full((nr, nb), np.nan)
    fb = np.full((nr, nb), np.nan)
    for i in range(nr):
        if ok[i]:
            Ib[i] = It[i][base[i]][:nb]
            fb[i] = frac[i][base[i]][:nb]
    It_full, frac_full = It, frac
    It, frac = Ib, fb
    outer = np.ones_like(frac, dtype=bool)
    crit = []
    ns = It.shape[1]
    for i in range(nr):
        for k in range(1, ns - 1):
            if np.isnan(It[i, k]) or It[i, k] < 1.0:
                continue
            ring = []
            for di, dk in ((0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1)):
                ring.append(It[(i + di) % nr, k + dk])
            ring = np.array(ring)
            if np.any(np.isnan(ring)):
                continue
            s = np.sign(ring - It[i, k])
            nchg = int(np.sum(s != np.roll(s, 1)))
            if np.all(s > 0):
                crit.append(('min', i, k))
            elif np.all(s < 0):
                crit.append(('max', i, k))
            elif nchg >= 4:
                crit.append(('saddle', i, k))
    rep['crit'] = [(t, float(th[i]), float(frac[i, k]), float(It[i, k])) for t, i, k in crit]
    # grid minimum of It and its d0
    j = np.nanargmin(It_full)
    i, k = np.unravel_index(j, It_full.shape)
    rep['centre_min'] = (float(It_full[i, k]), float(th[i]), float(frac_full[i, k]), float(d0[i, k]))
    rep['nsamples'] = int((~np.isnan(It_full)).sum())
    return rep


def fmt(rep):
    s = []
    s.append('K=%.8g rays=%d ok=%d nonstar=%d failed=%d chk=%.1e  It: grid min %.4f, deepest min %.3f -> orders 0..%d covered'
             % (rep['K'], rep['nrays'], rep['ok'], rep['nonstar'], rep['failed_samples'], rep['chk_max'],
                rep['It_min_grid'], rep['It_deep_min'], rep['nmax']))
    s.append('  samples %d; decreasing runs of It (It >= 1) on %d rays, %d runs; smallest integer margins %s; with It >= %d: %s'
             % (rep['nsamples'], rep['nonmono_rays'], rep['nruns'],
                [tuple(round(x, 4) for x in r) for r in rep['worst_runs']], NMIN + 1,
                [tuple(round(x, 4) for x in r) for r in rep['runs_ge4']]))
    bad = []
    for n, v in rep['levels'].items():
        full = v['unreached'] == 0
        if v['c0'] or v['c2p'] or (full and v['c1'] != rep['nrays']) or (full and v['marks'] >= 0 and v['marks'] != v['expected']):
            bad.append('n=%d: rays with 0/1/>=2 crossings %d/%d/%d (unreached %d), affine marks %d (expected %d)'
                       % (n, v['c0'], v['c1'], v['c2p'], v['unreached'], v['marks'], v['expected']))
    s.append('  integer levels: orders %d..%d present (all rays reach order %d); anomalies (0 or >=2 crossings on a ray that reaches the level, or wrong number of affine marks): %s'
             % (min(rep['levels']) if rep['levels'] else -1, rep['nmax_any'], rep['nmax'], '; '.join(bad) if bad else 'none'))
    if rep['least_transverse']:
        lt = rep['least_transverse']
        s.append('  least transverse crossing (orders >= %d): dIt/du = %.3g (median %.3g) at order %d, theta %.4f, rho/rho_s %.6f'
                 % (NMIN, lt[0], lt[1], lt[2], lt[3], lt[4]))
    s.append('  discrete critical points of It on the base grid (It >= 1 only): %d %s' % (len(rep['crit']), [tuple(round(x, 4) if isinstance(x, float) else x for x in c) for c in rep['crit'][:6]]))
    s.append('  grid minimum of It: %s (It, theta, rho/rho_s, d0)' % (rep['centre_min'],))
    return '\n'.join(s)


def main():
    scratch = pathlib.Path(sys.argv[1])
    sub = sys.argv[3] if len(sys.argv) > 3 else 'census'
    files = sorted(glob.glob(str(scratch/sub/'K*.npz')), key=lambda f: float(pathlib.Path(f).stem[1:]))
    lines = []
    for f in files:
        rep = analyze(f)
        t = fmt(rep)
        print(t, flush=True)
        lines.append(t)
    if len(sys.argv) > 2:
        pathlib.Path(sys.argv[2]).write_text('\n'.join(lines) + '\n')


if __name__ == '__main__':
    main()
