"""Four numerical probes of order-free structure, on the census in research/census_roots.csv.gz.

They test ideas in README.md. None of them proves anything: the census has 33,912 solutions of orders
0 to 5 on 39 levels of K, in double precision.

  1. Geometric law. TAIL_STABILIZATION.md and TAIL_BANDS.md prove that for large order n the solutions are
     the level  Phi = -eps_n c_n  of one function, with eps_(n+1)/eps_n = exp(-pi*gamma/omega),
     gamma = sqrt(3m-1), omega = sqrt(25-35m)/2, m the upper root of K = 8 m^3 (1-m)^2 (1-2m).
     Here: on each census line of fixed (K, g, sign) the ratio of successive gaps in p = P(0).
  2. A chart. With r = log(slope ratio) and l = normalized length, are the level curves K = const of one
     order nested in the (r, l) plane, so that the order is a single-valued surface over (r, l)?
  3. An order clock. At fixed K and r, are solutions with more nodes longer?
  4. Coincidences. ADS_LAGRANGIAN.md: a compact detached family contains two distinct profiles with the same
     (K, slope ratio, length). Do two census solutions of one order and sign come close to that?

Profiles are joined with the integrator of the second pass through order_four_vs_census.profile.
Even orders are oriented so that the left end has G''(0) < 0. Odd orders have the same sign of G''(0) at
both ends, which labels two families ('-' and '+'); each is listed with its mirror image.

Run:  python3 order_free_probes.py [processes, default 6] [--plot]     (numpy, scipy; matplotlib for --plot)
"""
import csv
import gzip
import math
import pathlib
import sys
from collections import defaultdict
from multiprocessing import Pool

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'independent-2026-12-17-order-four'))
import order_four_vs_census as T  # noqa: E402


def ratio_probe(rows):
    lines = defaultdict(lambda: defaultdict(list))
    for r in rows:
        lines[(r['K'], r['g'], r['initial_sign'])][int(r['n'])].append(float(r['p']) + float(r['p_low']))
    by_level = defaultdict(list)
    for (K, _, _), d in lines.items():
        if all(len(d.get(n, [])) == 1 for n in range(1, 6)):
            gap = np.diff([d[n][0] for n in range(1, 6)])
            if np.all(gap > 0) or np.all(gap < 0):
                by_level[float(K)].append(gap[1:]/gap[:-1])
    print('1. ratio of successive gaps in P(0) on lines of fixed (K, g, sign); median [10%, 90%]')
    print('   K          predicted  lines   orders 1,2,3          orders 2,3,4          orders 3,4,5')
    for K in sorted(by_level):
        m = T.upper_root(K)
        pred = math.exp(-math.pi*math.sqrt(3*m - 1)/(math.sqrt(25 - 35*m)/2))
        a = np.array(by_level[K])
        cols = ['%.3f [%.3f, %.3f]' % (np.median(a[:, j]), np.quantile(a[:, j], .1), np.quantile(a[:, j], .9))
                for j in range(3)]
        print('   %-9.5g  %.3f     %4d   %s' % (K, pred, len(a), '  '.join(cols)))
    print('   lines used: %d of %d (one solution of each order 1 to 5, gaps of one sign)\n'
          % (sum(len(v) for v in by_level.values()), len(lines)))


def curves(prof):
    """{(order, family): {K: array of (r, l, U_left, U_right) sorted by r}}"""
    out = defaultdict(lambda: defaultdict(list))
    for x in prof:
        n, neg = x['n'], x['L']['d'] < 0
        r = math.log(x['h']/(1 - x['h']))
        u = [2*math.log(e['g']) + math.log(e['p']) for e in (x['L'], x['R'])]
        if n % 2 == 0:
            out[(n, 'e')][x['K']].append((r, x['l'], u[0], u[1]) if neg else (-r, x['l'], u[1], u[0]))
        else:
            fam = '-' if neg else '+'
            out[(n, fam)][x['K']] += [(r, x['l'], u[0], u[1]), (-r, x['l'], u[1], u[0])]
    return {k: {K: np.array(sorted(v)) for K, v in d.items()} for k, d in out.items()}


def thin(c, dr=0.01):
    keep = [0]
    for i in range(1, len(c)):
        if c[i, 0] - c[keep[-1], 0] >= dr:
            keep.append(i)
    return c[keep]


def chart_probe(cv):
    print('2. is each order a single-valued surface over (r, l)?  A level curve is compared with the next')
    print('   lower level by interpolation in r; a point counts as a crossing if it lies below by more than')
    print('   three times the local interpolation error.')
    for key in sorted(cv):
        levels = sorted(cv[key])
        tested, pairs, worst = 0, 0, None
        for Ka, Kb in zip(levels[:-1], levels[1:]):
            a, b = thin(cv[key][Ka]), thin(cv[key][Kb])
            if len(a) < 5:
                continue
            res = np.abs(a[1:-1, 1] - (a[:-2, 1] + (a[2:, 1] - a[:-2, 1])*(a[1:-1, 0] - a[:-2, 0])/(a[2:, 0] - a[:-2, 0])))
            sel = (b[:, 0] >= a[0, 0]) & (b[:, 0] <= a[-1, 0])
            if not sel.any():
                continue
            diff = b[sel, 1] - np.interp(b[sel, 0], a[:, 0], a[:, 1])
            i = np.clip(np.searchsorted(a[1:-1, 0], b[sel, 0]), 0, len(res) - 1)
            tol = np.array([res[max(j - 2, 0):j + 3].max() for j in i]) + 1e-6
            tested += int(sel.sum())
            if (diff < -3*tol).any():
                pairs += 1
                worst = worst or (Ka, Kb, int((diff < -3*tol).sum()), float(b[sel, 0][np.argmin(diff)]))
        note = '' if not worst else '   first: K %.5g -> %.5g, %d points, near r = %.2f' % worst
        print('   order %d family %s: %2d levels, %5d points tested, level pairs with a crossing: %d%s'
              % (key + (len(levels), tested, pairs, note)))
    print()


def clock_probe(cv):
    print('3. length at equal slopes (r = 0), by order and family')
    for K in (0.0003, 0.002, 0.01, 0.02, 0.03, 0.038):
        row = []
        for key in sorted(cv):
            c = cv[key].get(K)
            if c is not None and c[0, 0] < 0 < c[-1, 0]:
                row.append('%d%s %.4f' % (key + (np.interp(0.0, c[:, 0], c[:, 1]),)))
        print('   K = %-7g' % K, '   '.join(row))
    print()


def coincidence_probe(cv):
    print('4. two points of one level curve within 0.2% of the range in (r, l) but more than 5% apart in the')
    print('   endpoint values (U_left, U_right)')
    for key in sorted(cv):
        hits, where, pts = 0, [], 0
        for K, a in sorted(cv[key].items()):
            if len(a) < 8:
                continue
            pts += len(a)
            b = a/(np.ptp(a, axis=0) + 1e-12)
            iu = np.triu_indices(len(a), 1)
            near = np.hypot(b[:, None, 0] - b[None, :, 0], b[:, None, 1] - b[None, :, 1])[iu] < 2e-3
            far = np.hypot(b[:, None, 2] - b[None, :, 2], b[:, None, 3] - b[None, :, 3])[iu] > 5e-2
            k = int((near & far).sum())
            if k:
                hits += k
                i = iu[0][np.argmax(near & far)]
                where.append('K=%g near r=%.1f' % (K, a[i, 0]))
        print('   order %d family %s: %5d points, pairs: %3d  %s' % (key + (pts, hits, '; '.join(where[:4]))))
    print()


def figure(cv):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    keys = [(2, 'e'), (3, '-'), (3, '+'), (4, 'e'), (5, '-'), (5, '+')]
    fig, axes = plt.subplots(2, 3, figsize=(15, 8.5))
    for key, ax in zip(keys, axes.flat):
        for K, c in sorted(cv[key].items()):
            ax.plot(c[:, 0], c[:, 1], '-', lw=.6, color=plt.cm.viridis(K/0.0439))
        ax.set_title('order %d, family %s' % key)
        ax.set_xlabel('r = log slope ratio')
        ax.set_ylabel('normalized length l')
        ax.grid(alpha=.3)
    fig.suptitle('Census solutions: level curves K = const (dark: small K, light: large K), points joined in order of r')
    fig.tight_layout()
    fig.savefig(HERE / 'sheets_length_ratio.png', dpi=80)


def main():
    args = [a for a in sys.argv[1:] if a != '--plot']
    with gzip.open(T.C.TABLE, 'rt') as fh:
        rows = list(csv.DictReader(fh))
    ratio_probe(rows)
    with Pool(int(args[0]) if args else 6) as pool:
        prof = pool.map(T.profile, rows, chunksize=16)
    good = [x for x in prof if x['ok'] and x['nodes'] == x['n']]
    print('profiles joined with the recorded node count: %d of %d\n' % (len(good), len(prof)))
    cv = curves(good)
    chart_probe(cv)
    clock_probe(cv)
    coincidence_probe(cv)
    if '--plot' in sys.argv:
        figure(cv)


if __name__ == '__main__':
    main()
