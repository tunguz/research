"""Hand-over map, pass 2: collar coverage over K in [0.030, K_*), the gap list and the figure.

Reads SCRATCH/ho_trace_K*_b*.npz written by ho_trace.py. Floating point only (long-double shots,
double analysis). Writes small text/csv outputs and a figure into OUT (default: SCRATCH).

For each level K:
  * the stable curve (both arcs, each cut at the double end A_dbl, i.e. the first sign change of
    G''(0)), in the scaled plane (mu, nu) of NEAR_EXTREMAL_LIMIT.md; extreme arc = r > 0 on the stable shot
    (the definition of Experiment 1);
  * three tube choices for the normal chart: min(f * local radius of curvature, medial-axis distance)
    with f = 0.5 (Experiment 1's rule, in scaled coordinates, with the medial axis replacing its absolute
    cap 0.3), f = 0.8, and the medial-axis distance alone (the exact injectivity radius of the normal chart
    of the closed curve, up to a 1 % polygon tolerance);
  * the radial chart from the centre c = axis data of the lower homogeneous state (the profile G = m_-),
    which is globally injective when the curve is star-shaped from c (checked);
  * for every order n with 1e-9 <= eps_n(K) (deeper orders are sampled only to 1e-11 in distance),
    the number of crossings of the level I = n + 1 along each normal (inside the tube) and along each ray.
Order n counts as covered by a criterion if it meets every normal/ray of the extreme arc (both signs)
exactly once (inside the tube for the normal criteria). n_c(K) = smallest n such that every order
n' >= n (up to the deepest sampled one) is covered.

Depth of order n at K: eps_n(K) = exp(-(n+1) pi gamma/omega) (exact). Upper part of order n: eps_n(K) >= eps_h.
Gap: 4 <= n < n_c(K), eps_n(K) < eps_h and K <= K_n (the order exists; M_n - K_n is negligible here).

Run:  python3 ho_analysis.py SCRATCH [OUT]
"""
import glob
import math
import os
import pathlib
import sys

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path('ho_scratch')
OUT = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else SCRATCH
KSTAR = 32/729
NLOW = 1e-9          # deepest depth analysed


def Kn(n):
    l = n + 3
    b = 10/(3*l*(l + 1) - 8)
    m = (1 - b)/3
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def gam_om(K):
    lo, hi = 1/3, 0.5
    for _ in range(200):
        m = 0.5*(lo + hi)
        if 8*m**3*(1 - m)**2*(1 - 2*m) > K:
            lo = m
        else:
            hi = m
    m = 0.5*(lo + hi)
    return math.sqrt(3*m - 1), 0.5*math.sqrt(25 - 35*m)


def eps_n(n, K):
    g, o = gam_om(K)
    return math.exp(-(n + 1)*math.pi*g/o)


def tau_of(n, K):
    l = n + 3
    b = 10/(3*l*(l + 1) - 8)
    return math.log(KSTAR/K)/b**2


def load_branch(K, b):
    z = np.load(SCRATCH / ('ho_trace_K%.7g_b%+d.npz' % (K, b)))
    z = {k: z[k] for k in z.files}
    A = z['A']
    g0, p0 = np.exp(A[:, 0]), np.exp(A[:, 1])
    d0 = K/(2*g0*p0) - 2*(1 - g0)*(p0 - g0)
    s0 = np.sign(np.median(d0[1:min(20, len(d0))]))
    flip = np.where((np.arange(len(d0)) > 3) & (np.sign(d0) != s0))[0]
    cut = flip[0] if len(flip) else len(d0)
    n = len(d0)
    for k, v in list(z.items()):
        if hasattr(v, 'shape') and v.ndim >= 1 and v.shape[0] == n:
            z[k] = v[:cut]
    z['sign'] = '+' if s0 < 0 else '-'          # sign of W(-1) = -sign G''(0) (Experiment 1 convention)
    X = z['X']
    z['sig'] = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(X, axis=0), axis=1))])
    rmin = z['rmin'].copy()
    z['extreme'] = rmin > 0
    kap = np.linalg.norm(np.gradient(z['nu'], z['sig'], axis=0), axis=1)
    kap = np.maximum.reduce([kap, np.roll(kap, 1), np.roll(kap, -1)])
    z['kap'] = kap
    return z


def seg_dist(P, X):
    """Distance from points P (k,2) to the polyline X (closed)."""
    A = X
    B = np.roll(X, -1, axis=0)
    AB = B - A
    L2 = np.maximum(np.sum(AB*AB, axis=1), 1e-300)
    out = np.empty(len(P))
    for i, p in enumerate(P):
        t = np.clip(np.sum((p - A)*AB, axis=1)/L2, 0, 1)
        q = A + t[:, None]*AB
        out[i] = np.min(np.linalg.norm(q - p, axis=1))
    return out


def medial(X, nu, closed):
    """Medial-axis (injectivity) distance along the inward normal -nu for each point of X."""
    res = np.zeros(len(X))
    for i in range(len(X)):
        lo, hi = 0.0, 6.0
        for _ in range(40):
            d = 0.5*(lo + hi)
            P = X[i] - d*nu[i]
            if seg_dist(P[None, :], closed)[0] >= d*(1 - 1e-2):
                lo = d
            else:
                hi = d
        res[i] = lo
    return res


def crossings(Ivals, dvals, lev, cap=np.inf):
    """Crossings of I = lev along a sampled line (valid samples only, d <= cap).
    Returns (count, first d, gap flag)."""
    ok = np.isfinite(Ivals) & (Ivals > 0) & np.isfinite(dvals) & (dvals <= cap)
    if ok.sum() < 2:
        return 0, np.nan, True
    idx = np.where(ok)[0]
    gap = bool(np.any(np.diff(idx) > 1))
    s = Ivals[idx] - lev
    d = dvals[idx]
    ch = np.where(np.sign(s[:-1]) != np.sign(s[1:]))[0]
    first = np.nan
    if len(ch):
        k = ch[0]
        t = s[k]/(s[k] - s[k + 1])
        first = math.exp(math.log(d[k]) + t*(math.log(d[k + 1]) - math.log(d[k])))
    return len(ch), first, gap


def mono_reach(Ivals, dvals, g, o, cap=np.inf):
    """Largest depth reached along the line before I stops decreasing (or the cap)."""
    ok = np.isfinite(Ivals) & (Ivals > 0) & (dvals <= cap)
    idx = np.where(ok)[0]
    if len(idx) < 2:
        return np.nan
    I = Ivals[idx]
    run = I[0]
    for k in range(1, len(I)):
        if idx[k] != idx[k - 1] + 1 or I[k] > I[k - 1] + 1e-9:
            break
        run = I[k]
    return math.exp(-math.pi*g*run/o)


def analyse(K):
    Bs = [load_branch(K, b) for b in (1, -1)]
    g, o = float(Bs[0]['gam']), float(Bs[0]['om'])
    closed = np.concatenate([Bs[0]['X'], Bs[1]['X'][::-1][:-1]])
    Xc = Bs[0]['Xc']
    ang = np.unwrap(np.arctan2(closed[:, 1] - Xc[1], closed[:, 0] - Xc[0]))
    star = bool(np.all(np.diff(ang) > 0) or np.all(np.diff(ang) < 0))
    nmax = int(math.floor(-math.log(NLOW)*o/(math.pi*g))) - 1
    orders = list(range(1, nmax + 1))
    crit = ['N0.5', 'N0.8', 'Nmed', 'Rext', 'Rall']
    cov = {c: {n: True for n in orders} for c in crit}
    reach = {c: np.inf for c in crit}
    info = dict(K=K, gam=g, om=o, star=star, nmax=nmax)
    for B in Bs:
        ex = B['extreme']
        med = medial(B['X'], B['nu'], closed)
        B['med'] = med
        caps = {'N0.5': np.minimum(0.5/B['kap'], med), 'N0.8': np.minimum(0.8/B['kap'], med), 'Nmed': med}
        D = B['D']
        for i in range(len(B['X'])):
            if ex[i]:
                for c, cap in caps.items():
                    reach[c] = min(reach[c], mono_reach(B['I'][i], D, g, o, cap[i]*(1 + 1e-9)))
                    for n in orders:
                        if not cov[c][n]:
                            continue
                        cnt, first, gap = crossings(B['I'][i], D, n + 1, cap[i]*(1 + 1e-9))
                        if cnt != 1:
                            cov[c][n] = False
            RD, RI = B['RD'][i], B['RI'][i]
            r = mono_reach(RI, RD, g, o)
            keys = ['Rall'] + (['Rext'] if ex[i] else [])
            for c in keys:
                reach[c] = min(reach[c], r)
                for n in orders:
                    if not cov[c][n]:
                        continue
                    cnt, first, gap = crossings(RI, RD, n + 1)
                    if cnt != 1:
                        cov[c][n] = False
        info['arc_' + B['sign']] = (float(B['sig'][-1]), float(B['sig'][ex][-1]) if ex.any() else 0.0)
        info['medmin_' + B['sign']] = float(med[ex].min())
        info['rhomin_' + B['sign']] = float((1/B['kap'][ex]).min())
    for c in crit:
        nc = None
        for n in orders:
            if all(cov[c][k] for k in orders if k >= n):
                nc = n
                break
        info['nc_' + c] = nc
        info['reach_' + c] = reach[c]
        info['cov_' + c] = cov[c]
    return info


def main():
    files = sorted(glob.glob(str(SCRATCH / 'ho_trace_K*_b+1.npz')))
    Ks = sorted({float(f.split('_K')[1].split('_b')[0]) for f in files
                 if os.path.exists(f.replace('_b+1', '_b-1'))})
    rows = [analyse(K) for K in Ks]
    OUT.mkdir(parents=True, exist_ok=True)
    crit = ['N0.5', 'N0.8', 'Nmed', 'Rext', 'Rall']
    lines = ['# collar map (floating point): n_c = lowest order from which every analysed order (eps_n >= 1e-9)',
             '# meets every extreme normal (inside the tube) / every ray exactly once; N(K) = lowest order present',
             '# (K <= K_n); eps(n_c) = depth of that order. None: not reached up to the deepest analysed order.',
             '# K gamma star N(K) ' + '  '.join('nc_%s eps(nc_%s)' % (c, c) for c in crit)]
    for r in rows:
        K = r['K']
        N = next(n for n in range(0, 10**4) if K <= Kn(n))
        lines.append('%.10g %.4f %d %3d  ' % (K, r['gam'], r['star'], N) + '  '.join(
            '%4s %.2e' % (r['nc_' + c], eps_n(r['nc_' + c], K) if r['nc_' + c] else float('nan')) for c in crit))
    (OUT / 'ho_collar_map.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    np.save(OUT / 'ho_rows.npy', np.array(rows, dtype=object), allow_pickle=True)


if __name__ == '__main__':
    main()
