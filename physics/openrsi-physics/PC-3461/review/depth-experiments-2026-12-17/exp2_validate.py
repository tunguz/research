"""Experiment 2: validation of the shooting solver of exp2_core.py.

1. Census rows (research/census_roots.csv.gz) of orders 4 and 5 at the four highest K levels
   that carry these orders.  The whole fiber at each such level is traced independently of the
   census; each sampled row (K, g, p, g_right, p_right) is located on it and solved exactly on its
   census line (six gluing equations, K_L = K, g_L = g).  Compared: P(left axis) with p + p_low,
   G and P at the right axis with g_right(+low), p_right(+low), the order and the sign.
2. Peaks.  Odd n = 5, 7, 9, 11: maximum of K on the reflection-symmetric branch (exp2_upper),
   compared with C_n of ODD_PEAKS.md (quoted there to 2e-19).  Even n = 4..12: the Kerr resonance
   curve has its maximum K_n at the homogeneous seed, as FINITE_EVEN.md proves (M_n = K_n).
3. Integrator self-consistency: the saved odd peak centres (odd_peak_centres.txt) glue with
   residual ~1e-16, and residuals agree for Taylor degree 20/30/40 and step caps 0.8/l, 0.4/l.

Run from this folder:  python3 -B exp2_validate.py [--scratch DIR]  > exp2_validation.txt
"""
import argparse
import csv
import gzip
import os
import pathlib
import random
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
PROJECT = HERE.parent.parent

ODD_PEAKS = {1: '0.0384916351357525703', 3: '0.0427656803818467404', 5: '0.0435243652327894866',
             7: '0.0437393847008362702', 9: '0.0438187673067775402', 11: '0.0438535262956886775'}


def census_rows():
    with gzip.open(PROJECT / 'research' / 'census_roots.csv.gz', 'rt') as fh:
        return list(csv.DictReader(fh))


def census_fiber(U, n, K):
    """The whole order-n fiber at level K, traced by exp2_upper from a Kerr vertex (K < K_n) or from
    the reflection-symmetric profile (K_n < K < C_n, odd n)."""
    o = U.Order(n)
    if K < o.od['Kn']:
        verts, _ = U.kerr_vertices(o, [K])
        X0 = verts[K]
        Xm = np.r_[X0[4:7], 0.0, X0[0:3], 1.0 / X0[7]]
        dd = (X0 - Xm) / o.S
        dd[7] = np.log(abs(X0[7] / Xm[7]))
        o.size = max(np.linalg.norm(dd), 1e-3)
    else:
        _, _, sym = U.symmetric_branch(o, [K])
        X0 = sym[K]
        o.size = 0.05
    pts, closed = U.trace_fiber(o, K, X0)
    return o, pts, closed


def solve_census_row(U, o, pts, row):
    """Locate the census row on the traced fiber (crossing g_L = g nearest in P), then solve the census
    line (six gluing equations, K_L = K, g_L = g) by Newton from there."""
    core = U.C()
    K = float(row['K'])
    g, p = float(row['g']), float(row['p'])
    PL = pts[:, 2] * pts[:, 1] + 2 * pts[:, 0] * (1 - pts[:, 0])
    d = pts[:, 0] - g
    idx = np.where(np.sign(d[:-1]) * np.sign(d[1:]) <= 0)[0]
    if len(idx) == 0:
        return None, 'g not reached on the fiber'
    cands = []
    for k in idx:
        w = d[k] / (d[k] - d[k + 1]) if d[k] != d[k + 1] else 0.0
        cands.append((abs(PL[k] + w * (PL[k + 1] - PL[k]) - p), pts[k] + w * (pts[k + 1] - pts[k])))
    X0 = min(cands, key=lambda c: c[0])[1]
    f = o.fiber_sys(K)

    def h(X):
        out = f(X)
        if out is None:
            return None
        r, D = out
        row_g = np.zeros(8)
        row_g[0] = 1.0
        return np.append(r, X[0] - g), np.vstack([D, row_g])
    X, its = U.solve_newton(h, X0, o.S, np.r_[o.rs6, 1.0, 1.0], maxit=30)
    if X is None or abs(X[2] * X[1] + 2 * X[0] * (1 - X[0]) - p) > 1e-8:
        # two solutions of the census line can lie close together where the line is nearly tangent to a
        # small fiber; restart with the left germ moved to the census P(0)
        X1 = X0.copy()
        X1[1] = (p - 2 * g * (1 - g)) / X1[2]
        Xb, _ = U.solve_newton(h, X1, o.S, np.r_[o.rs6, 1.0, 1.0], maxit=30)
        if Xb is not None and (X is None or abs(Xb[2] * Xb[1] + 2 * Xb[0] * (1 - Xb[0]) - p) <
                               abs(X[2] * X[1] + 2 * X[0] * (1 - X[0]) - p)):
            X = Xb
    if X is None:
        return None, 'no convergence'
    PL = X[2] * X[1] + 2 * X[0] * (1 - X[0])
    PR = X[6] * X[5] + 2 * X[4] * (1 - X[4])
    return X, dict(n=o.n, K=K, g=g, p=p + float(row['p_low']), gR=float(row['g_right']) + float(row['g_right_low']),
                   pR=float(row['p_right']) + float(row['p_right_low']), PL=PL, GR=X[4], PR=PR,
                   order=o.gl.order(X), sign=int(np.sign(X[3])), csign=int(row['initial_sign']),
                   KR=core.kval(np.r_[X[4:7], X[7] * X[3]]), ncross=len(idx))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--scratch', default=os.environ.get('EXP2_SCRATCH', 'exp2_scratch'))
    ap.add_argument('--per-level', type=int, default=8)
    args = ap.parse_args()
    os.environ['EXP2_SCRATCH'] = str(pathlib.Path(args.scratch).resolve())
    import exp2_upper as U
    core = U.C()

    print('# Experiment 2 validation (double precision Taylor shooting, exp2_core.py)')
    print()
    print('## 1. Census rows of orders 4 and 5 at the four highest census K levels carrying them')
    print('For each level the whole order-n fiber is traced by exp2_upper.py (independently of the census).')
    print('Each sampled census row is then located on it (the crossing of g_L = g closest in P) and solved')
    print('exactly on its census line (K and g fixed).  dP = P(left axis) - (p + p_low); dG_right,')
    print('dP_right the same at the right axis; order and sign of W = G\'\'\'/G at the left axis against the')
    print('census n and initial_sign.  "crossings" = number of fiber points with g_L = g (the census line')
    print('meets the circle that many times).')
    print()
    rows = census_rows()
    rng = random.Random(3461)
    print('| n | K | tau | g | p (census) | dP | dG_right | dP_right | order | sign | crossings |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    worst = 0.0
    ok = tot = 0
    for n in (4, 5):
        levels = sorted({float(r['K']) for r in rows if int(r['n']) == n})[-4:]
        for K in levels:
            pool = [r for r in rows if int(r['n']) == n and float(r['K']) == K]
            o, pts, closed = census_fiber(U, n, K)
            tauK = core.tau_of_K(n, K)
            for r in rng.sample(pool, min(args.per_level, len(pool))):
                tot += 1
                X, info = solve_census_row(U, o, pts, r)
                if X is None:
                    print(f'| {n} | {K:.12g} | {tauK:.3f} | {float(r["g"]):.10g} | {float(r["p"]):.15g} | {info} | | | | | |')
                    continue
                dP = info['PL'] - info['p']
                dG = info['GR'] - info['gR']
                dPR = info['PR'] - info['pR']
                good = abs(dP) < 1e-9 and abs(dG) < 1e-8 and abs(dPR) < 1e-8 and info['order'] == n \
                    and info['sign'] == info['csign']
                ok += good
                worst = max(worst, abs(dP))
                print(f'| {n} | {K:.12g} | {tauK:.3f} | {info["g"]:.10g} | {info["p"]:.15g} | {dP:.1e} | {dG:.1e} | {dPR:.1e} '
                      f'| {info["order"]}/{n} | {info["sign"]:+d}/{info["csign"]:+d} | {info["ncross"]} |')
    print()
    print(f'{ok} of {tot} rows reproduced (|dP| < 1e-9, |dG_right|, |dP_right| < 1e-8, same order and sign); '
          f'largest |dP| {worst:.2e}.')
    print()
    print('## 2. Peaks')
    print()
    print('| n | parity | K_n (Kerr resonance) | peak, this solver | peak, notes | relative difference |')
    print('|---|---|---|---|---|---|')
    from mpmath import mp, mpf
    mp.dps = 30
    for n in range(4, 13):
        o = U.Order(n)
        Kn = o.od['Kn']
        if n % 2:
            peak, zpk, _ = U.symmetric_branch(o, [])
            ref = ODD_PEAKS[n] if n in ODD_PEAKS else None
            rel = f'{float((mpf(peak) - mpf(ref)) / mpf(ref)):.1e}' if ref else 'n/a (not in ODD_PEAKS.md table)'
            print(f'| {n} | odd | {Kn:.17g} | {peak:.17g} | {ref or "-"} (ODD_PEAKS.md) | {rel} |')
        else:
            verts, Ks = U.kerr_vertices(o, [Kn * (1 - 1e-4)])
            print(f'| {n} | even | {Kn:.17g} | max on the Kerr resonance curve {Ks.max():.17g} (at the seed) '
                  f'| M_n = K_n (FINITE_EVEN.md) | {Ks.max() / Kn - 1:.1e} |')
    print()
    print('## 3. Integrator self-consistency')
    print()
    cen = (PROJECT / 'odd_peak_centres.txt').read_text().split('\n')
    print('| n | K of saved centre | K_n peak (ODD_PEAKS.md) | max gluing residual, degree 30, cap 0.8/l |')
    print('|---|---|---|---|')
    for line in cen:
        f = line.split()
        if not f or int(f[0]) > 13:
            continue
        nn = int(f[0])
        z = [float(v) for v in f[1:5]]
        gl = core.Glue(nn)
        X = np.array(z + z[:3] + [1.0])
        r, okk = gl.residual(X, False)
        print(f'| {nn} | {core.kval(z):.17g} | {ODD_PEAKS.get(nn, "-")} | {np.max(np.abs(r)):.1e} |')
    print()
    d = sorted(pathlib.Path(os.environ['EXP2_SCRATCH']).glob('exp2_fibers_n05.npz'))
    if d:
        dat = np.load(d[0])
        X = dat['X_15.0'][len(dat['X_15.0']) // 3]
        print('Fiber point n = 5, tau = 15 (large amplitude): max gluing residual for several settings')
        for N, Hf in [(20, 0.8), (30, 0.8), (30, 0.4), (40, 0.4)]:
            gl = core.Glue(5, N=N, Hfac=Hf)
            r, okk = gl.residual(X, False)
            print(f'  Taylor degree {N}, step cap {Hf}/l: {np.max(np.abs(r)):.1e}')


if __name__ == '__main__':
    main()
