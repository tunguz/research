"""The straight lines of research/detached/general/experiment.md, section 3, at small K (floating point).

Theorem there: for fixed n and small K the (g, p)-line  X = 3/2 + Z/4,  X = (1-g)/(lambda_n K^(nu/2)),
Z = sqrt(2) p / sqrt(K), meets the order-n set at least four times: three times near g = 1 (in the
large-warp chart, X ~ (Z + 1/Z)^nu) and once more at g = O(K^((1+nu)/2)).
Here: lambda_n(K) is measured on the census (median of (1-g)/eps^nu over |rho| < 0.3, sk_edges.py); the line
is sampled from p = 0+ (X = 3/2) to g -> 0, It is computed, and every crossing of It = n+1 is located.
For every crossing the ray from c(K) through it is reported, with the number of times that ray meets the
order-n set (from a direct dense shot along the ray), to show the two statements are compatible.

Run:  python sk_fourline.py CENSUSDIR OUT.npz K1,K2,... n1,n2,...
"""
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_lib as C          # noqa: E402
from sk_cross import crossings  # noqa: E402
import cx_census as CC      # noqa: E402

NU = (math.sqrt(5) - 1)/2


def lam(census, K, n):
    K_, c, R = crossings(census, nmax=n + 1)
    r = R[R[:, 0] == n]
    g, p, D = np.exp(r[:, 4]), np.exp(r[:, 5]), np.exp(r[:, 6])
    eps = np.sqrt(2*g)*(p + D); rho = (D - p)/(D + p)
    sel = (r[:, 4] > r[:, 5]) & (r[:, 4] > r[:, 6]) & (np.abs(rho) < 0.3)
    return float(np.median(((1 - g)/eps**NU)[sel]))


def It_at(lg, lp, K):
    o = C.shot(lg, lp, K, want=2)
    if o[0] == -1 and o[1] == 2:
        return o[3]
    return np.nan if o[0] == -1 else np.inf      # inf: escape side (outside the stable curve)


def sample_line(K, lmb):
    s = lmb*K**(NU/2)
    # parameter u = log(1 - g) from log(1.5 s) (p = 0) to log(1 - g_lo), g_lo = 1e-6 K^((1+nu)/2)
    u0 = math.log(1.5*s) + 1e-9
    u1 = math.log(1 - 1e-6*K**((1 + NU)/2))
    us = np.concatenate([math.log(1.5*s) + np.logspace(-6, math.log10(math.log(1/(1.5*s)) - 1e-3), 400)])
    def pt(u):
        omg = math.exp(u)              # 1 - g
        g = 1 - omg
        if g <= 0:
            return None
        X = omg/s
        p = 2*math.sqrt(2)*math.sqrt(K)*(X - 1.5)
        return math.log(g) if g < 0.5 else math.log1p(-omg), math.log(p), X, math.sqrt(2)*p/math.sqrt(K)
    pts = []
    for u in us:
        q = pt(u)
        if q:
            pts.append((u,) + q)
    # dense in log g on the small-g end
    lgs = np.linspace(math.log(0.5), math.log(1e-4*K**((1 + NU)/2)), 400)
    for lg in lgs:
        g = math.exp(lg); omg = 1 - g; u = math.log(omg)
        X = omg/s; p = 2*math.sqrt(2)*math.sqrt(K)*(X - 1.5)
        pts.append((u, lg, math.log(p), X, math.sqrt(2)*p/math.sqrt(K)))
    pts.sort(key=lambda q: q[1], reverse=True)     # g decreasing
    return pts, s


def main():
    census_dir = pathlib.Path(sys.argv[1]); out = sys.argv[2]
    Ks = [float(x) for x in sys.argv[3].split(',')]; ns = [int(x) for x in sys.argv[4].split(',')]
    store = {}
    for K in Ks:
        cen = census_dir/('K%.8g.npz' % K)
        c = C.centre(K)
        for n in ns:
            lmb = lam(cen, K, n)
            pts, s = sample_line(K, lmb)
            lg = np.array([q[1] for q in pts]); lp = np.array([q[2] for q in pts])
            It = np.array([It_at(a, b, K) for a, b in zip(lg, lp)])
            # refine where It jumps across the level or the side changes
            for _ in range(8):
                newl = []
                for k in range(len(lg) - 1):
                    a, b = It[k], It[k + 1]
                    jump = (not np.isfinite(a)) != (not np.isfinite(b)) or (np.isfinite(a) and np.isfinite(b) and abs(a - b) > 0.1)
                    if jump:
                        newl.append(k)
                if not newl:
                    break
                for k in reversed(newl):
                    ml, mp = 0.5*(lg[k] + lg[k + 1]), 0.5*(lp[k] + lp[k + 1])
                    lg = np.insert(lg, k + 1, ml); lp = np.insert(lp, k + 1, mp); It = np.insert(It, k + 1, It_at(ml, mp, K))
            L = n + 1
            fin = np.isfinite(It)
            cr = []
            for k in range(len(lg) - 1):
                if fin[k] and fin[k + 1] and (It[k] - L)*(It[k + 1] - L) < 0:
                    w = (L - It[k])/(It[k + 1] - It[k])
                    A = np.array([lg[k] + w*(lg[k + 1] - lg[k]), lp[k] + w*(lp[k + 1] - lp[k])])
                    cr.append(A)
            # exits of the return region along the line (side changes)
            exits = int(np.sum(np.isfinite(It[:-1]) != np.isfinite(It[1:])))
            rows = []
            for A in cr:
                g = math.exp(A[0]); X = (1 - g)/s; Z = math.sqrt(2)*math.exp(A[1])/math.sqrt(K)
                th = math.atan2(A[1] - c[1], A[0] - c[0])
                # the census ray from c(K) through A (cx_census.ray_job: stable-curve bisection, depth samples,
                # adaptive refinement); count its crossings of It = n+1, ignoring the last 10^-11 rho_s
                ray = CC.ray_job((K, c, [th]))[0]
                v = np.where(ray['out'][:, 1] == 2, ray['out'][:, 3], np.nan)
                v = v[(ray['dist'] >= 1e-11*ray['rho_s']) & ~np.isnan(v)]
                ncr = int(np.sum((v[:-1] - L)*(v[1:] - L) < 0))
                rows.append((A[0], A[1], X, Z, th, ncr))
            store[(K, n)] = dict(lmb=lmb, lg=lg, lp=lp, It=It, rows=np.array(rows), c=c, s=s)
            print('K=%.0e n=%d lambda_n(K)=%.4f: %d crossings of It=%d on the (g,p)-line (%d samples, %d side changes)'
                  % (K, n, lmb, len(rows), L, len(lg), exits), flush=True)
            for r in rows:
                print('    log g=%9.5f log p=%8.3f  X=%8.3f Z=%9.3f | ray from c(K) at angle %.5f meets order %d %d time(s)'
                      % (r[0], r[1], r[2], r[3], r[4], n, r[5]), flush=True)
    np.save(out, store, allow_pickle=True)


if __name__ == '__main__':
    main()
