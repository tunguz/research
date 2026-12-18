"""Analysis of the parallel-line corner censuses (sk_lines.py output). Floating point.

For every line (fixed kappa) and every order n reached: number of crossings of It = n+1 (must be 1),
the face coordinate sigma of the crossing, and the slope dIt/dsigma there. Face coordinates:
  V1: sigma = (log p + log D)/2 at fixed kappa = log(D/p)   (face g = 0)
  V2: sigma = (log g + log D)/2 at fixed kappa = log(g/D)   (face p = 0)
  V3: sigma = (log g + log p)/2 at fixed kappa = log(p/g)   (face D = 0)
These are K-independent coordinates of the corner, so the crossing positions can be compared across K.
Samples closer than 10^-11 rho_s to the stable curve are ignored.

Run:  python sk_lines_analyze.py LINESDIR [nmax=10] > out.txt
      python sk_lines_analyze.py LINESDIR slopes > lines_slopes.txt   (smallest dIt/dsigma at the crossings)
"""
import glob
import math
import pathlib
import sys

import numpy as np


def sig_of(chart, A, K):
    lg, lp = A[..., 0], A[..., 1]
    lD = math.log(K/2) - lg - lp
    return {'V1': (lp + lD)/2, 'V2': (lg + lD)/2, 'V3': (lg + lp)/2}[chart]


def analyze(f, nmax):
    z = dict(np.load(f))
    K = float(z['K']); chart = str(z['chart']); kap = z['kappa']; th = float(z['theta'])
    e = np.array([math.cos(th), math.sin(th)])
    res = []
    for i in range(len(kap)):
        if not z['ok'][i]:
            res.append(None); continue
        d = z['dist'][i]; o = z['out'][i]; rs = z['rho_s'][i]
        good = (~np.isnan(d)) & (o[:, 1] == 2) & (d >= 1e-11*rs)
        It = o[good, 3]; rho = rs - d[good]
        if len(It) < 2:
            res.append(None); continue
        A = z['start'][i][None, :] + rho[:, None]*e[None, :]
        sg = sig_of(chart, A, K)
        sg_s = sig_of(chart, (z['start'][i] + rs*e)[None, :], K)[0]
        row = dict(kappa=kap[i], ntrans=int(z['ntrans'][i]), sig_s=sg_s, It_deep=It[-1], It0=It[0], cross={})
        for n in range(nmax + 1):
            s = np.sign(It - (n + 1)); ch = np.where(s[1:]*s[:-1] < 0)[0]
            pos = []
            for k in ch:
                w = (n + 1 - It[k])/(It[k + 1] - It[k])
                sgk = sg[k] + w*(sg[k + 1] - sg[k])
                slope = (It[k + 1] - It[k])/(sg[k + 1] - sg[k])
                pos.append((sgk, slope))
            row['cross'][n] = pos
        res.append(row)
    return K, chart, res


def slopes(d):
    for f in sorted(glob.glob(str(d/'lines_*.npz'))):
        K, ch, res = analyze(f, 10)
        s = '%s K=%.0e  min dIt/dsigma at crossings (kappa of min):' % (ch, K)
        for n in (0, 1, 2, 3, 4, 6, 8, 10):
            best = (1e99, None)
            for r in res:
                if r is None:
                    continue
                for p, sl in r['cross'][n]:
                    if sl < best[0]:
                        best = (sl, r['kappa'])
            s += ' n%d %.2f(%.2f)' % (n, best[0], best[1] if best[1] is not None else float('nan'))
        print(s)


def main():
    d = pathlib.Path(sys.argv[1])
    if len(sys.argv) > 2 and sys.argv[2] == 'slopes':
        slopes(d); return
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    files = sorted(glob.glob(str(d/'lines_*.npz')))
    out = {}
    for f in files:
        K, chart, res = analyze(f, nmax)
        out[(chart, K)] = res
        nl = len(res); ok = [r for r in res if r]
        nonstar = sum(r['ntrans'] != 1 for r in ok)
        bad = []
        reached = {}
        for n in range(nmax + 1):
            c0 = sum(1 for r in ok if len(r['cross'][n]) == 0 and r['It_deep'] > n + 1 and r['It0'] < n + 1)
            c2 = [r['kappa'] for r in ok if len(r['cross'][n]) >= 2]
            neg = [r['kappa'] for r in ok if any(sl <= 0 for _, sl in r['cross'][n])]
            reached[n] = sum(1 for r in ok if len(r['cross'][n]) == 1)
            reached[n] = '%d' % reached[n] + ('(+%d start beyond)' % sum(1 for r in ok if r['It0'] > n + 1) if any(r['It0'] > n + 1 for r in ok) else '')
            if c0 or c2 or neg:
                bad.append('n=%d: 0-crossing %d, >=2 crossings at kappa %s, non-positive slope at %s'
                           % (n, c0, np.round(c2, 3).tolist()[:6], np.round(neg, 3).tolist()[:6]))
        It0 = [r['It0'] for r in ok]
        print('%s K=%.0e lines %d with samples %d non-star %d; It at first sample %.4f..%.4f; lines with one crossing per order 0..%d: %s'
              % (chart, K, nl, len(ok), nonstar, min(It0), max(It0), nmax, ' '.join(reached[n] for n in range(nmax + 1))))
        print('   anomalies: ' + ('; '.join(bad) if bad else 'none'))
    # convergence across K: sigma_n(kappa) at a few kappa values
    print()
    print('Crossing positions sigma_n(kappa), K decreasing left to right within a cell (1e-3 1e-4 1e-6 1e-9 1e-12 where present), and the stable curve sigma_s')
    for chart in ('V1', 'V2', 'V3'):
        Ks = sorted({K for (c, K) in out if c == chart}, reverse=True)
        if not Ks:
            continue
        kaps = {'V1': [-3, -2, -1, 0, 0.5, 0.65, 0.693, 0.75, 0.9, 1.5, 2.5, 4],
                'V2': [-4, -3, -2, -1, 0, 1, 2, 3, 4], 'V3': [-4, -3, -2, -1, 0, 1, 2, 3, 4]}[chart]
        print(chart)
        for kv in kaps:
            cells = []
            for n in (0, 1, 2, 4, 8, 's'):
                vals = []
                for K in Ks:
                    res = [r for r in out[(chart, K)] if r]
                    r = min(res, key=lambda r: abs(r['kappa'] - kv))
                    if abs(r['kappa'] - kv) > 0.05:
                        vals.append('x'); continue
                    if n == 's':
                        vals.append('%.3f' % r['sig_s'])
                    else:
                        vals.append('/'.join('%.3f' % p for p, _ in r['cross'][n]) or '-')
                cells.append(('n=%s: ' % n) + ' '.join(vals))
            print('  kappa=%5.2f  ' % kv + ' | '.join(cells))


if __name__ == '__main__':
    main()
