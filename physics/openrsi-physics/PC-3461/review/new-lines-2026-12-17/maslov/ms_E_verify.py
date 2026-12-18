"""Re-sample candidate self-intersections of fixed-K main-half curves (log kappa, log ell) densely. FLOATING POINT.

For a candidate crossing between polygon segments i and j of the main half (ms_E_D.py), solve the order-n
problem on M extra rays inside each of the two ray intervals (stable curve by bisection, then It = n + 1), and
intersect the two dense arcs. A crossing that survives with a clear angle is a pair of distinct profiles of one
order with the same (K, kappa, ell) modulo reversal.

Run:  python ms_E_verify.py DATA_DIR OUT_TXT M procs K:n[:maxcand] [K:n ...]     (needs MS_LIB)
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_acid import solve  # noqa: E402
from ms_E_D import seg_intersections  # noqa: E402


def main_half_idx(z):
    out, th, c = z['out'], z['th'], z['c']
    lk = out[:, 16]; N = len(lk); main = lk > 0; m = main.astype(int)
    starts = np.where((m == 1) & (np.roll(m, 1) == 0))[0]
    if main.all():
        thp = np.arctan2(np.log(out[:, 7]) - c[1], np.log(out[:, 6]) - c[0]) % (2*math.pi)
        starts = np.array([int(np.searchsorted(th, float(np.median(thp)))) % N])
    if len(starts) != 1:
        return None
    order = np.roll(np.arange(N), -starts[0]); return order[main[order]]


def dense_arc(z, ja, jb, M):
    """solutions on M rays strictly between rays ja and jb (consecutive along the main half), plus the ends"""
    K, c, n = float(z['K']), z['c'], int(z['n'])
    tha, thb = float(z['th'][ja]), float(z['th'][jb])
    if thb < tha - math.pi:
        thb += 2*math.pi
    if tha < thb - math.pi:
        tha += 2*math.pi
    rho = lambda j: float(np.hypot(*(z['A'][j] - c))) + float(z['d'][j])
    pts = [(z['out'][ja, 16], math.log(z['out'][ja, 17]))]
    for k in range(1, M + 1):
        f = k/(M + 1)
        th = tha + f*(thb - tha)
        rg = (1 - f)*rho(ja) + f*rho(jb)
        dg = math.exp((1 - f)*math.log(z['d'][ja]) + f*math.log(z['d'][jb]))
        r = solve(c, th, K, n, rg, dg)
        if r is None:
            return None
        pts.append((r['out'][16], math.log(r['out'][17])))
    pts.append((z['out'][jb, 16], math.log(z['out'][jb, 17])))
    return np.array(pts)


def job(args):
    fn, i, j, M = args
    z = dict(np.load(fn))
    order = main_half_idx(z)
    A = dense_arc(z, order[i], order[i + 1], M)
    B = dense_arc(z, order[j], order[j + 1], M)
    if A is None or B is None:
        return (float(z['K']), int(z['n']), i, j, None)
    hits = seg_intersections(A, B, False)
    res = []
    for a, b, p in hits:
        da = A[a + 1] - A[a]; db = B[b + 1] - B[b]
        ang = abs(math.atan2(da[0]*db[1] - da[1]*db[0], da @ db))
        ang = min(ang, math.pi - ang)
        res.append((float(p[0]), float(p[1]), ang))
    # separation of the dense arcs where they are closest (if no hit)
    dmin = float(min(np.min(np.hypot(*(B - a).T)) for a in A))
    return (float(z['K']), int(z['n']), i, j, (res, dmin))


def main():
    d = pathlib.Path(sys.argv[1]); outtxt = sys.argv[2]; M = int(sys.argv[3]); procs = int(sys.argv[4])
    jobs = []
    for spec in sys.argv[5:]:
        parts = spec.split(':'); Ks, n = parts[0], int(parts[1]); mx = int(parts[2]) if len(parts) > 2 else 6
        fn = d/('ms_K%s_n%d.npz' % (Ks, n))
        z = dict(np.load(fn))
        order = main_half_idx(z)
        H = np.column_stack([z['out'][order, 16], np.log(z['out'][order, 17])])
        hits = seg_intersections(H, H, True)
        # crossings with a segment within 20 of a kappa = 1 end are mostly near-coincidences of the two arcs
        # leaving the hairpin walls; they are checked only after the far ones
        N = len(H)
        far = [h for h in hits if min(h[0], N - 2 - h[1]) > 20]
        near = [h for h in hits if min(h[0], N - 2 - h[1]) <= 20]
        far.sort(key=lambda h: -abs(h[1] - h[0]))
        hits = far + near
        for i, j, p in hits[:mx]:
            jobs.append((fn, i, j, M))
    with Pool(procs) as pool:
        res = pool.map(job, jobs, chunksize=1)
    with open(outtxt, 'w') as fh:
        fh.write('# K n seg_i seg_j | crossings of the dense arcs (log kappa, log ell, angle rad) | min separation\n')
        for K, n, i, j, r in res:
            if r is None:
                fh.write('K=%g n=%d %d %d | dense sampling failed\n' % (K, n, i, j)); continue
            hits, dmin = r
            fh.write('K=%g n=%d segments %d/%d | %s | min separation %.2e\n'
                     % (K, n, i, j, ', '.join('(%.5f, %.5f, %.2e)' % h for h in hits) if hits else 'none', dmin))
    print(open(outtxt).read())


if __name__ == '__main__':
    main()
