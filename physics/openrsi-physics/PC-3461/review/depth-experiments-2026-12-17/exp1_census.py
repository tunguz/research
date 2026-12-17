"""Experiment 1, validation against the census (research/census_roots.csv.gz).

For every census solution at the K levels of Experiment 1:
  * the real phase I of exp1_shoot.cpp is evaluated at the left data (g, p + p_low); it must be
    n + 1 for a solution of order n;
  * on each census line (fixed K, left g, initial sign) the crossings p_inf of the vertical line
    with the zero set of Phi are located by bisection on the finite witness;
  * each solution is attached to the nearest crossing, with gap delta_n = |log p_n - log p_inf|,
    and the ratio delta_{n+1}/delta_n of consecutive orders on the same line is compared with
    exp(-pi gamma/omega), the ratio predicted by Phi + eps_n c_n = 0;
  * c~_n = |d Phi~/d log p| delta_n / eps_n (Phi~ normalization of exp1_depth.py; the derivative
    from the variational equations at the crossing) is tabulated by order, to show c_n -> c_inf.

Run:  python3 exp1_census.py SCRATCH [processes]      (writes exp1_census.txt here)
"""
import csv
import gzip
import math
import os
import pathlib
import sys
from collections import defaultdict
from multiprocessing import Pool

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
KS = [0.0001, 0.001, 0.004, 0.01, 0.016, 0.02, 0.026, 0.03, 0.032, 0.034, 0.036, 0.038, 0.04]


def side(lg, lp_hi, lp_lo, K):
    import exp1_depth as E
    o = E.shot((lg, lp_hi), (0.0, lp_lo), K, mode=0)
    return int(o[0])


def crossings(lg, lo, hi, K, n=48):
    """Sign changes of the witness side along log p in [lo, hi] (zero set of Phi), refined by bisection."""
    xs = np.linspace(lo, hi, n)
    ss = [side(lg, x, 0.0, K) for x in xs]
    out = []
    for i in range(n - 1):
        if ss[i] != 0 and ss[i + 1] != 0 and ss[i] != ss[i + 1]:
            a, b, sa = xs[i], xs[i + 1], ss[i]
            base = a
            ta, tb = 0.0, b - a
            for _ in range(80):
                t = 0.5*(ta + tb)
                s = side(lg, base, t, K)
                if s == 0:
                    break
                if s == sa:
                    ta = t
                else:
                    tb = t
                if tb - ta < 1e-19:
                    break
            out.append((base, 0.5*(ta + tb)))
    return out


def dphi_dlogp(lg, base, t, K, gam):
    import exp1_depth as E
    gv, inf = E.var_grad((lg, base), (0.0, t), K, gam)
    return None if gv is None else abs(gv[1])


def job(K):
    import exp1_depth as E
    m, gam, om, AK = E.constants(K)
    q = math.exp(-math.pi*gam/om)
    rows = []
    with gzip.open(ROOT/'research'/'census_roots.csv.gz', 'rt') as fh:
        for r in csv.DictReader(fh):
            if abs(float(r['K']) - K) < 1e-12*K:
                rows.append(r)
    dI = []
    lines = defaultdict(list)
    for r in rows:
        n = int(r['n'])
        g, p, pl = float(r['g']), float(r['p']), float(r['p_low'])
        lg, lp, lpl = math.log(g), math.log(p), pl/p
        o = E.shot((lg, lp), (0.0, lpl), K, mode=1)
        if o[0] == -1 and o[1] == 1:
            dI.append(abs(o[14] - (n + 1)))
        lines[(r['g'], r['initial_sign'])].append((n, lg, lp + lpl))
    res = dict(K=K, q=q, nrows=len(rows), nI=len(dI), dI_med=float(np.median(dI)) if dI else np.nan,
               dI_max=float(np.max(dI)) if dI else np.nan, dI_1e4=int(sum(x > 1e-4 for x in dI)))
    ratios = defaultdict(list)
    cts = defaultdict(list)
    for (gs, sgn), pts in lines.items():
        lg = pts[0][1]
        lps = [x[2] for x in pts]
        lo, hi = min(lps) - 0.6, max(lps) + 0.6
        cr = crossings(lg, lo, hi, K)
        if not cr:
            continue
        crv = [b + t for b, t in cr]
        # attach each solution to the nearest crossing
        att = defaultdict(dict)
        for n, _, lp in pts:
            j = int(np.argmin([abs(lp - c) for c in crv]))
            dl = abs(lp - crv[j])
            if n in att[j]:
                att[j][n] = None              # two solutions of one order near one crossing: skip
            else:
                att[j][n] = dl
        for j, dct in att.items():
            der = None
            for n in sorted(dct):
                if dct[n] is None:
                    continue
                if n + 1 in dct and dct[n + 1] is not None and dct[n] > 0:
                    ratios[n].append(dct[n + 1]/dct[n])
                if dct[n] < 0.05:
                    if der is None:
                        der = dphi_dlogp(lg, cr[j][0], cr[j][1], K, gam) or -1
                    if der > 0:
                        cts[n].append(der*dct[n]/math.exp(-(n + 1)*math.pi*gam/om))
    res['ratios'] = {n: (len(v), float(np.median(v)), float(np.percentile(v, 25)), float(np.percentile(v, 75)))
                     for n, v in sorted(ratios.items()) if v}
    res['ct'] = {n: (len(v), float(np.median(v)), float(np.min(v)), float(np.max(v)))
                 for n, v in sorted(cts.items()) if v}
    return res


def main():
    scratch = sys.argv[1] if len(sys.argv) > 1 else str(HERE/'exp1_scratch')
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    ks = [float(x) for x in os.environ.get('EXP1_KS', '').split(',') if x] or KS
    out = ['Census validation of Experiment 1 (exp1_census.py)', '']
    with Pool(procs) as pool:
        res = pool.map(job, ks)
    for R in res:
        out.append('K = %g: %d census rows; real phase at the left data for %d of them: |I - (n+1)| median %.1e, '
                   'max %.1e, %d above 1e-4' % (R['K'], R['nrows'], R['nI'], R['dI_med'], R['dI_max'], R['dI_1e4']))
        out.append('   gap ratio delta_{n+1}/delta_n on census lines (count, median [quartiles]) vs exp(-pi gamma/omega) '
                   '= %.4f:' % R['q'])
        out.append('      ' + '; '.join('%d->%d: %d %.4f [%.4f, %.4f]' % (n, n + 1, *v) for n, v in R['ratios'].items()))
        out.append('   c~_n = |dPhi~/dlog p| delta_n/eps_n at the census solutions within 0.05 of the crossing '
                   '(count, median [min, max]):')
        out.append('      ' + '; '.join('n=%d: %d %.4f [%.4f, %.4f]' % (n, *v) for n, v in R['ct'].items()))
    txt = '\n'.join(out) + '\n'
    (HERE/'exp1_census.txt').write_text(txt)
    print(txt)


if __name__ == '__main__':
    # exp1_depth reads the scratch folder from sys.argv[1] at import time
    main()
