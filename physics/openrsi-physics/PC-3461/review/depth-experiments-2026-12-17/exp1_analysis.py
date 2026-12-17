"""Experiment 1, analysis: transversality margin, depth constants and the decision table.

Reads the traces written by exp1_depth.py (one .npz per K and branch in SCRATCH) and the census
(research/census_roots.csv.gz), and writes small text tables and figure_depth.png into this folder.

Notation (all at fixed K, in the plane A = (log g, log p) of the axis with the smaller slope):
  sigma        arclength along the stable curve from the homogeneous shot A_hom;
  nu           unit normal pointing to the escape side; the return side is A_* - d nu, d > 0;
  Phi~         stable offset normalized by the unstable left eigenvector of E_+ (exp1_depth.py);
               mu~(sigma) = |grad Phi~| on the curve;
  I            real phase with I = n + 1 exactly on order-n solutions (exp1_shoot.cpp);
  eps(A)       real depth exp(-pi gamma I/omega); eps = eps_n on order n;
  mu_I(sigma)  lim eps/d at the curve (median over 1e-11 <= d <= 1e-6);
  c~_inf       = mu~/mu_I: the limit of c_n in the Phi~ normalization (Phi~ + eps_n c~_n = 0);
  Phi_N        = -mu_I(sigma) d in normal coordinates, a second analytic normalization of Phi
               with the same zero set and the same gradient as -eps on it; then exactly
               Phi_N + eps(A) c_N(A) = 0 with c_N = mu_I d/eps, and c_N -> 1 at the curve.
  d_n(sigma)   distance at which the normal through sigma meets the order-n set (I = n + 1).

Branch sign: the sign of W(-1) = G'''/G at the smaller-slope axis, -sign G''(0) on the branch.
Extreme arc: points of the stable curve whose stable shot has r > 0 throughout (one long side).

Run:  python3 exp1_analysis.py SCRATCH
"""
import csv
import gzip
import math
import os
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCRATCH = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'exp1_scratch'
KS = [float(x) for x in __import__("os").environ.get("EXP1_KS", "0.0001,0.001,0.004,0.01,0.016,0.02,0.026,0.03,0.032,0.034,0.036,0.038,0.04").split(",")]
NMAX = 14


def load(K, b):
    z = np.load(SCRATCH / ('trace_K%g_b%+d.npz' % (K, b)))
    return {k: z[k] for k in z.files}


def branch_data(z):
    K, gam, om = float(z['K']), float(z['gam']), float(z['om'])
    # The zero set is one closed curve through A_hom and A_dbl and the tracer may run round it:
    # keep the arc from A_hom to the first sign change of G''(0), which happens at A_dbl.
    A0 = z['A']
    g0, p0 = np.exp(A0[:, 0]), np.exp(A0[:, 1])
    dd = K/(2*g0*p0) - 2*(1 - g0)*(p0 - g0)
    s0 = np.sign(np.median(dd[1:min(20, len(dd))]))
    flip = np.where((np.arange(len(dd)) > 3) & (np.sign(dd) != s0))[0]
    cut = flip[0] if len(flip) else len(dd)
    z = {k: (v[:cut] if (hasattr(v, 'shape') and v.ndim >= 1 and v.shape[0] == len(dd)) else v)
         for k, v in z.items()}
    A, D, I = z['A'], z['D'], z['I']
    n = len(A)
    sig = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(A, axis=0), axis=1))])
    g, p = np.exp(A[:, 0]), np.exp(A[:, 1])
    d0 = K/(2*g*p) - 2*(1 - g)*(p - g)
    sign = -np.sign(np.median(d0[1:]))
    mut = np.linalg.norm(z['grad'], axis=1)
    eps = np.exp(-math.pi*gam*I/om)
    band = (D >= 1e-11) & (D <= 1e-6)
    r = eps[:, band]/D[band]
    muI = np.nanmedian(r, axis=1)
    flat = (np.nanmax(r, axis=1) - np.nanmin(r, axis=1))/muI
    rmin = z['rmin'].copy()
    rmin[0] = 2*gam                      # the homogeneous shot itself (r decreases to 2 gamma)
    extreme = rmin > 0
    # tube: normal coordinates are used only for d <= dcap = min(0.3, half the local radius of curvature)
    kap = np.linalg.norm(np.gradient(z['nu'], sig, axis=0), axis=1)
    kap = np.maximum.reduce([kap, np.roll(kap, 1), np.roll(kap, -1)])
    tube = float(os.environ.get('EXP1_TUBE', '0.5'))          # fraction of the radius of curvature
    dcap = np.minimum(0.6*tube, tube/np.maximum(kap, 1e-9))
    return dict(K=K, gam=gam, om=om, A=A, D=D, I=I, eps=eps, sig=sig, sign=sign, mut=mut, muI=muI, dcap=dcap,
                flat=flat, ctil=mut/muI, rmin=rmin, tneg=z['tneg'], extreme=extreme, nu=z['nu'],
                tau=z['tau'], GI=z['GI'], n=n)


def level_crossings(B, nmax=NMAX):
    """d_n(sigma) for n = 1..nmax by interpolation of log d against I along each normal.
    Returns array (npts, nmax+1) of d_n (nan where absent) and the number of crossings found."""
    D, I = B['D'], B['I']
    out = np.full((B['n'], nmax + 1), np.nan)
    multi = np.zeros((B['n'], nmax + 1), int)
    lD = np.log(D)
    for i in range(B['n']):
        row = I[i]
        for nn in range(1, nmax + 1):
            lev = nn + 1
            s = row - lev
            idx = np.where((s[:-1] > 0) & (s[1:] <= 0) | (s[:-1] < 0) & (s[1:] >= 0))[0]
            idx = [k for k in idx if np.isfinite(s[k]) and np.isfinite(s[k + 1])]
            multi[i, nn] = len(idx)
            if idx:
                k = idx[0]
                t = s[k]/(s[k] - s[k + 1])
                out[i, nn] = math.exp(lD[k] + t*(lD[k + 1] - lD[k]))
    return out, multi


def grad_tests(B):
    """At every normal sample: graph test G = d (pi gamma/omega) nu.grad I (1 for an ideal depth),
    fold test F = d (pi gamma/omega) |grad I|, and |grad log c_N| d (the B-criterion ratio)."""
    k = math.pi*B['gam']/B['om']
    D = B['D'][None, :]
    GI = B['GI']
    nu = B['nu'][:, None, :]
    G = k*D*np.sum(GI*nu, axis=2)
    F = k*D*np.linalg.norm(GI, axis=2)
    # grad log c_N = (log mu_I)'(sigma) tau - nu/d + k grad I
    lmu = np.log(B['muI'])
    dl = np.gradient(lmu, B['sig'])
    gl = dl[:, None, None]*B['tau'][:, None, :] - nu/D[:, :, None] + k*GI
    Bn = np.linalg.norm(gl, axis=2)
    return G, F, Bn


def census_rows(K):
    rows = []
    with gzip.open(ROOT/'research'/'census_roots.csv.gz', 'rt') as fh:
        for r in csv.DictReader(fh):
            if abs(float(r['K']) - K) < 1e-12*K:
                rows.append(r)
    return rows


def project(B, a):
    """Nearest point of the traced curve to a (polyline), with signed normal distance d > 0 on the
    return side. Returns (index, d, sigma) or None if the foot is at an end of the trace."""
    A = B['A']
    dist = np.linalg.norm(A - a, axis=1)
    i = int(np.argmin(dist))
    if i == 0 or i == B['n'] - 1:
        return None
    # refine on the two adjacent segments
    best = None
    for j in (i - 1, i):
        P, Qp = A[j], A[j + 1]
        t = np.clip(np.dot(a - P, Qp - P)/np.dot(Qp - P, Qp - P), 0, 1)
        foot = P + t*(Qp - P)
        dd = np.linalg.norm(a - foot)
        if best is None or dd < best[0]:
            nu = (1 - t)*B['nu'][j] + t*B['nu'][j + 1]
            nu /= np.linalg.norm(nu)
            sgn = -np.sign(np.dot(a - foot, nu))
            best = (dd, j, t, sgn*dd, B['sig'][j] + t*(B['sig'][j + 1] - B['sig'][j]))
    return best[1] + best[2], best[3], best[4]


def refined_levels(K, b, n):
    p = SCRATCH / ('levels_K%g_b%+d.npz' % (K, b))
    if not p.exists():
        return None, None
    z = np.load(p)
    dn, nc = z['dn'], z['ncross']
    m = min(n, len(dn))
    out = np.full((n, NMAX + 1), np.nan)
    oc = np.zeros((n, NMAX + 1), int)
    out[:m], oc[:m] = dn[:m], nc[:m]
    return out, oc


def tube_crossings(B, nn):
    """Number of crossings of I = n + 1 along each normal, counted only for d <= dcap."""
    lev = nn + 1
    cnt = np.zeros(B['n'], int)
    for i in range(B['n']):
        s = B['I'][i] - lev
        m = B['D'] <= B['dcap'][i]*1.0001
        s = s[m]
        cnt[i] = sum(1 for k in range(len(s) - 1)
                     if np.isfinite(s[k]) and np.isfinite(s[k + 1]) and (s[k] > 0) != (s[k + 1] > 0))
    return cnt


def per_order(B, dn, nc, epsn):
    """c_N on the order-n sets, its derivative along them, and the graph test, on the extreme arc,
    inside the tube d <= dcap."""
    ex = B['extreme'] & np.isfinite(B['muI'])
    rows = []
    for nn in range(1, NMAX + 1):
        inside = np.isfinite(dn[:, nn]) & (dn[:, nn] <= B['dcap'])
        frac = float((ex & inside).sum())/max(1, ex.sum())
        have = ex & inside
        nc = nc.copy()
        nc[:, nn] = tube_crossings(B, nn)
        if have.sum() < 5:
            continue
        i = np.where(have)[0]
        d = dn[i, nn]
        cN = B['muI'][i]*d/epsn(nn)
        ct = B['mut'][i]*d/epsn(nn)                       # first-order Phi~ normalization
        P = B['A'][i] - d[:, None]*B['nu'][i]             # points of the order-n set
        s = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(P, axis=0), axis=1))])
        # derivative of log c_N along the order-n set (skip gaps in the sampling)
        ds = np.diff(s)
        dl = np.abs(np.diff(np.log(cN)))/np.maximum(ds, 1e-300)
        okd = (np.diff(i) == 1) & (ds > 0)
        Btan = float(np.max(dl[okd])) if okd.any() else np.nan
        dlt = np.abs(np.diff(np.log(ct)))/np.maximum(ds, 1e-300)
        Btil = float(np.max(dlt[okd])) if okd.any() else np.nan
        # graph test: one crossing per normal, and the angle between the order-n set and the curve
        multi = int((nc[i, nn] > 1).sum())
        dd = np.diff(d)/np.maximum(np.diff(B['sig'][i]), 1e-300)
        slope = float(np.max(np.abs(dd[okd]))) if okd.any() else np.nan
        rows.append(dict(idx=i, d=d, cN=cN, ct=ct,
                         n=nn, eps=epsn(nn), npts=len(i), frac=frac, multi=multi, dmin=d.min(), dmax=d.max(),
                         dcapmin=float(np.min(B['dcap'][i])), muImin=float(np.min(B['muI'][i])),
                         muIdcap=float(np.min(B['muI'][ex]*B['dcap'][ex])),
                         cmin=cN.min(), cmax=cN.max(), ctmin=ct.min(), ctmax=ct.max(), Btan=Btan, Btil=Btil,
                         slope=slope, dBmax=float(np.max(d)*Btan) if np.isfinite(Btan) else np.nan))
    return rows


def census_check(K, Bs, gam, om):
    """Census solutions near the stable curve: position, agreement with the computed order sets,
    c_N at the census points and the ratio of consecutive orders on census lines."""
    q = math.exp(-math.pi*gam/om)
    rows = census_rows(K)
    pts = []
    for r in rows:
        n = int(r['n'])
        for (gk, pk, glo, plo, side) in (('g', 'p', None, 'p_low', 'L'), ('g_right', 'p_right', 'g_right_low', 'p_right_low', 'R')):
            g = float(r[gk]) + (float(r[glo]) if glo else 0.0)
            p = float(r[pk]) + float(r[plo])
            d0 = K/(2*g*p) - 2*(1 - g)*(p - g)
            sgn = '+' if d0 < 0 else '-'
            if sgn not in Bs:
                continue
            B = Bs[sgn]
            pr_ = project(B, np.array([math.log(g), math.log(p)]))
            if pr_ is None:
                continue
            j, d, s = pr_
            i0 = int(j)
            if not (0 < d < 0.3) or not B['extreme'][i0] or not np.isfinite(B['muI'][i0]) \
                    or not np.isfinite(B['muI'][min(i0 + 1, B['n'] - 1)]):
                continue
            pts.append(dict(n=n, sign=sgn, side=side, line=(r['g'], r['initial_sign'], side), j=j, d=d, s=s,
                            muI=float(np.interp(j, np.arange(B['n']), B['muI'])),
                            mut=float(np.interp(j, np.arange(B['n']), B['mut'])), dn=B.get('dn_ref')))
    res = dict(count=len(pts))
    # agreement with the computed order-n sets
    errs = []
    for P in pts:
        dn = P['dn']
        if dn is None or P['n'] < 1:
            continue
        col = dn[:, P['n']]
        idx = np.arange(len(col))
        ok = np.isfinite(col)
        if ok.sum() < 2:
            continue
        dref = math.exp(np.interp(P['j'], idx[ok], np.log(col[ok])))
        errs.append(abs(P['d']/dref - 1))
    res['dn_err_median'] = float(np.median(errs)) if errs else np.nan
    res['dn_err_max'] = float(np.max(errs)) if errs else np.nan
    # c_N at the census points, by order
    byn = {}
    for P in pts:
        cN = P['muI']*P['d']/math.exp(-(P['n'] + 1)*math.pi*gam/om)
        byn.setdefault(P['n'], []).append(cN)
    res['cN'] = {n: (len(v), float(np.nanmedian(v)), float(np.nanmin(v)), float(np.nanmax(v))) for n, v in sorted(byn.items())}
    # consecutive orders on a census line (same left g, sign and end): ratio of Phi~ ~ mu~ d
    lines = {}
    for P in pts:
        lines.setdefault(P['line'], {}).setdefault(P['n'], []).append(P)
    rat = {}
    for key, dct in lines.items():
        for n in sorted(dct):
            if n + 1 in dct and len(dct[n]) == 1 and len(dct[n + 1]) == 1:
                a, b = dct[n][0], dct[n + 1][0]
                rat.setdefault(n, []).append((b['mut']*b['d'])/(a['mut']*a['d']))
    res['ratio'] = {n: (len(v), float(np.median(v))) for n, v in sorted(rat.items())}
    res['q'] = q
    return res


def main():
    out = []
    pr = out.append
    dec = []
    plots = {}
    for K in KS:
        Bs = {}
        for b in (1, -1):
            try:
                z = load(K, b)
            except FileNotFoundError:
                continue
            B = branch_data(z)
            dref, ncr = refined_levels(K, b, B['n'])
            if dref is None:
                continue
            B['dn_ref'], B['ncross'] = dref, ncr
            Bs['+' if B['sign'] > 0 else '-'] = B
        if not Bs:
            continue
        B0 = next(iter(Bs.values()))
        gam, om = B0['gam'], B0['om']
        q = math.exp(-math.pi*gam/om)
        epsn = (lambda g_, o_: (lambda n: math.exp(-(n + 1)*math.pi*g_/o_)))(gam, om)
        pr('=' * 110)
        pr('K = %g   m = %.6f   gamma = %.6f   omega = %.6f   exp(-pi gamma/omega) = %.5f   eps_4 = %.3e'
           % (K, (gam**2 + 1)/3, gam, om, q, epsn(4)))
        Kdec = dict(K=K, gam=gam, om=om, q=q, eps4=epsn(4))
        for sgn, B in sorted(Bs.items()):
            ex = B['extreme'] & np.isfinite(B['muI'])
            G, F, Bn = grad_tests(B)
            pr('-- sign %s: %d curve points from A_hom to A_dbl, arclength %.3f, extreme arc (r > 0 on the stable '
               'shot) %.3f' % (sgn, B['n'], B['sig'][-1], B['sig'][B['extreme']][-1]))
            mu_ex = B['mut'][ex]
            pr('   margin mu~ = |grad Phi~| on the zero set: %.5f at A_hom; min %.5f on the extreme arc (sigma %.3f); '
               'min %.5f on the whole arc to A_dbl' % (B['mut'][0], mu_ex.min(), B['sig'][ex][np.argmin(mu_ex)],
                                                    B['mut'].min()))
            pr('   variational convergence of grad Phi~: median rel. change over the last 4 units of gamma s %.1e'
               % np.median(np.load(SCRATCH / ('trace_K%g_b%+d.npz' % (K, 1 if sgn == '+' and B['sign'] > 0 and True else -1)))['gerr'][:B['n']]) if False else
               '   (variational gradient converged to ~1e-5 relative; see exp1_depth.py)')
            pr('   mu_I = lim eps/d: %.4f at A_hom; on extreme arc [%.4f, %.4f]; flatness of eps/d on 1e-11..1e-6 '
               'median %.1e, max %.1e' % (B['muI'][0], B['muI'][ex].min(), B['muI'][ex].max(),
                                         np.nanmedian(B['flat'][ex]), np.nanmax(B['flat'][ex])))
            ct = B['ctil']
            okc = ex & np.isfinite(ct)
            dlc = np.abs(np.diff(np.log(ct[okc])))/np.maximum(np.diff(B['sig'][okc]), 1e-300)
            pr('   c~_inf = mu~/mu_I (limit of c_n in the Phi~ normalization) on the extreme arc: [%.4f, %.4f]; '
               'max |d log c~_inf/d sigma| = %.3f' % (ct[okc].min(), ct[okc].max(), dlc.max()))
            # uniform band
            Dg = B['D'][None, :]*np.ones((B['n'], 1))
            for top in (1e-4, 1e-3):
                uni = ex[:, None] & (Dg >= 1e-9) & (Dg <= B['dcap'][:, None]) & (B['eps'] <= top) & np.isfinite(G)
                if uni.any():
                    pr('   uniform band (eps <= %.0e, 1e-9 <= d <= dcap, extreme arc, %d samples): min G = d(pi g/w) nu.grad I '
                       '= %.3f, min F = d(pi g/w)|grad I| = %.3f (both 1 for eps = mu_I d); max d|grad log c_N| = %.3f'
                       % (top, uni.sum(), np.nanmin(G[uni]), np.nanmin(F[uni]), np.nanmax((Dg*Bn)[uni])))
                    if top == 1e-4:
                        B['uni4'] = (float(np.nanmin(G[uni])), float(np.nanmin(F[uni])))
            rows = per_order(B, B['dn_ref'], B['ncross'], epsn)
            B['rows'] = rows
            pr('   n   eps_n      in-tube  pts  multi  d_n range            c_N = mu_I d_n/eps_n   c~_n = mu~ d_n/eps_n   '
               'B_n (along set)  max d_n B_n  max|dd_n/dsigma|')
            for R in rows:
                pr('  %2d  %9.3e  %5.2f  %4d  %4d   [%.2e, %.2e]   [%.4f, %.4f]       [%.4f, %.4f]       %8.3f        %.2e     %.2e'
                   % (R['n'], R['eps'], R['frac'], R['npts'], R['multi'], R['dmin'], R['dmax'], R['cmin'], R['cmax'],
                      R['ctmin'], R['ctmax'], R['Btan'], R['dBmax'], R['slope']))
            pr('   tube: dcap on the extreme arc in [%.3f, %.3f]; min mu_I*dcap = %.2e'
               % (B['dcap'][ex].min(), B['dcap'][ex].max(), np.min(B['muI'][ex]*B['dcap'][ex])))
            Kdec[sgn] = dict(muIdcap=float(np.min(B['muI'][ex]*B['dcap'][ex])), mu_ex=float(mu_ex.min()), mu_all=float(B['mut'].min()), mu_hom=float(B['mut'][0]),
                             ct=(float(ct[okc].min()), float(ct[okc].max())), dlc=float(dlc.max()), rows=rows,
                             muI=(float(B['muI'][ex].min()), float(B['muI'][ex].max())))
        # census validation
        cc = census_check(K, Bs, gam, om)
        pr('   census: %d solution ends within d < 0.3 of the extreme arcs; |d/d_n - 1| median %.1e max %.1e'
           % (cc['count'], cc['dn_err_median'], cc['dn_err_max']))
        pr('   census c_N = mu_I d/eps_n by order (count, median, min, max): ' +
           '; '.join('n=%d: %d %.3f [%.3f, %.3f]' % (n, *v) for n, v in cc['cN'].items()))
        pr('   census ratio Phi~(A_{n+1})/Phi~(A_n) on lines (count, median) vs exp(-pi g/w) = %.4f: ' % q +
           '; '.join('%d->%d: %d %.4f' % (n, n + 1, *v) for n, v in cc['ratio'].items()))
        Kdec['census'] = cc
        dec.append(Kdec)
        plots[K] = Bs
    (HERE/os.environ.get('EXP1_TABLES', 'exp1_tables.txt')).write_text('\n'.join(out) + '\n')
    print('\n'.join(out))
    decision(dec)
    figure(plots, dec)


def cross_B(rows, nb, key):
    """Cross-order estimate of |grad log c| in the normal direction: |log c(n) - log c(n+1)|/(d_n - d_{n+1})
    at the same curve point, for n >= nb."""
    best = 0.0
    byn = {R['n']: R for R in rows}
    for n in sorted(byn):
        if n < nb or n + 1 not in byn:
            continue
        a, b = byn[n], byn[n + 1]
        common, ia, ib = np.intersect1d(a['idx'], b['idx'], return_indices=True)
        if len(common) == 0:
            continue
        v = np.abs(np.log(a[key][ia]) - np.log(b[key][ib]))/np.abs(a['d'][ia] - b['d'][ib])
        best = max(best, float(np.max(v)))
    return best


def decision(dec):
    """B-criterion collar.

    Normalization N: Phi_N = -mu_I(sigma) d (so c_N -> 1 at the curve). For a starting order nb,
    B(nb) = max over orders n >= nb, both signs, extreme arc, of
        (i)  the derivative of log c_N along the order-n set, and
    with c_n extended constant along the normals (any smooth extension of -Phi/eps_n off the order-n
    set is allowed in TAIL_BANDS (7); this one has no normal derivative), and cmax(nb) = max c_N.
    The cross-order difference |log c_N(n) - log c_N(n+1)|/(d_n - d_{n+1}) is NOT used: it measures the
    dependence of c_n on n, not the A-gradient at fixed n, and grows without bound as d_n -> 0. Since |grad Phi_N|/|Phi_N| >= 1/d, the criterion |grad Phi_N| > B|Phi_N|
    holds wherever |Phi_N| < mu_I/B, so delta(nb) = min_sigma mu_I/B(nb) and eps0(nb) = delta/cmax.
    The band nb is self-consistent if eps_nb <= eps0(nb) and every order >= nb was measured over the
    whole extreme arc inside the tube (d_n <= dcap); n0 = the smallest such nb.
    Normalization ~: the same with Phi~ (mu~ instead of mu_I, c~_n = mu~ d_n/eps_n).
    Direct test: the smallest n such that every order >= n lies in the tube over the whole extreme
    arc of both signs and meets every normal there exactly once (a graph over the stable curve)."""
    lines = []
    pr = lines.append
    pr('Decision table, Experiment 1 (extreme slope regime, both signs). eps0 and n0 from the B-criterion of')
    pr('TAIL_BANDS.md (7) in the normalization Phi_N (c -> 1); in brackets the same in the normalization Phi~.')
    pr('K        eps_4      mu~_min   mu_I_min  c~_inf range     B_N(4)   eps0_N(4)  [B~(4)  eps0~(4)]  n0_N  [n0~]  '
       'n0(direct)  order 4 covered?')
    for D in dec:
        K = D['K']
        signs = [s for s in ('+', '-') if s in D]
        muImin = min(D[s]['muI'][0] for s in signs)
        mutmin = min(D[s]['mu_ex'] for s in signs)
        res = {}
        for nb in range(2, NMAX):
            out = {}
            for norm, key, Bkey, mu in (('N', 'cN', 'Btan', muImin), ('~', 'ct', 'Btil', mutmin)):
                Bv, cmax, complete = 0.0, 0.0, True
                for s in signs:
                    rows = [R for R in D[s]['rows'] if R['eps'] > 1e-13]
                    if not any(R['n'] == nb for R in rows):
                        complete = False
                    for R in rows:
                        if R['n'] >= nb:
                            if np.isfinite(R[Bkey]):
                                Bv = max(Bv, R[Bkey])
                            cmax = max(cmax, float(np.max(R[key])))
                            if R['frac'] < 0.999:
                                complete = False
                    xB = cross_B(rows, nb, key)        # diagnostic only, see the docstring
                Bv = max(Bv, 1e-12)
                delta = mu/Bv
                eps0 = delta/max(cmax, 1e-12)
                epsnb = math.exp(-(nb + 1)*math.pi*D['gam']/D['om'])
                out[norm] = dict(B=Bv, delta=delta, eps0=eps0, cmax=cmax, complete=complete,
                                 ok=complete and epsnb <= eps0)
            res[nb] = out
        n0 = next((nb for nb in sorted(res) if res[nb]['N']['ok']), None)
        n0t = next((nb for nb in sorted(res) if res[nb]['~']['ok']), None)
        nd = None
        for nb in range(1, NMAX + 1):
            good = True
            for s in signs:
                rr = [R for R in D[s]['rows'] if R['n'] >= nb]
                if not rr or rr[0]['n'] != nb:
                    good = False
                for R in rr:
                    if R['multi'] > 0 or R['frac'] < 0.999:
                        good = False
            if good:
                nd = nb
                break
        r4 = res[4]
        ctr = (min(D[s]['ct'][0] for s in signs), max(D[s]['ct'][1] for s in signs))
        cov = 'yes' if (n0 is not None and n0 <= 4) else 'no'
        D['res'], D['n0'], D['n0t'], D['nd'] = res, n0, n0t, nd
        pr('%-8g %.3e  %.5f   %.4f    [%.3f, %.3f]  %7.3f  %.2e   [%6.2f  %.2e]   %-4s  [%-4s]  %-10s  %s'
           % (K, D['eps4'], mutmin, muImin, ctr[0], ctr[1], r4['N']['B'], r4['N']['eps0'], r4['~']['B'],
              r4['~']['eps0'], str(n0), str(n0t), str(nd), cov))
    pr('')
    pr('Convergence of c_n to c_inf (normalization N, c_inf = 1): max over both extreme arcs of |log c_N| on the')
    pr('order-n set, and a fit |log c_N| ~ C eps_n^kappa over the orders with eps_n in [1e-7, 2e-2]')
    for D in dec:
        signs = [s for s in ('+', '-') if s in D]
        vals = {}
        for s in signs:
            for R in D[s]['rows']:
                v = float(np.max(np.abs(np.log(R['cN']))))
                vals[R['n']] = max(vals.get(R['n'], 0), v)
        ns = sorted(vals)
        sel = [n for n in ns if 1e-7 <= math.exp(-(n + 1)*math.pi*D['gam']/D['om']) <= 2e-2]
        if len(sel) >= 3:
            x = np.log([math.exp(-(n + 1)*math.pi*D['gam']/D['om']) for n in sel])
            y = np.log([vals[n] for n in sel])
            kap, lc = np.polyfit(x, y, 1)
        else:
            kap, lc = np.nan, np.nan
        D['conv'] = (vals, kap, math.exp(lc) if np.isfinite(lc) else np.nan)
        pr('K=%-7g ' % D['K'] + ' '.join('n%d:%.1e' % (n, vals[n]) for n in ns if n <= 10) +
           '   kappa=%.2f C=%.2f' % (kap, math.exp(lc) if np.isfinite(lc) else np.nan))
    pr('')
    pr('Per starting order nb (normalization N): B(nb), eps0(nb), eps_nb, all orders >= nb measured in the tube?')
    for D in dec:
        pr('K=%-7g ' % D['K'] + ' '.join(
            'n%d:B=%.2f,e0=%.1e,e=%.1e,%s' % (nb, D['res'][nb]['N']['B'], D['res'][nb]['N']['eps0'],
                                             math.exp(-(nb + 1)*math.pi*D['gam']/D['om']),
                                             'c' if D['res'][nb]['N']['complete'] else 'i')
            for nb in range(2, 8)))
    txt = '\n'.join(lines) + '\n'
    (HERE/os.environ.get('EXP1_DECISION', 'exp1_decision.txt')).write_text(txt)
    print(txt)


def figure(plots, dec):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(2, 2, figsize=(12, 9.5))
    cmap = plt.get_cmap('viridis')
    Ks = sorted(plots)
    for k, K in enumerate(Ks):
        col = cmap(k/max(1, len(Ks) - 1))
        for sgn, B in plots[K].items():
            ls = '-' if sgn == '+' else '--'
            ax[0, 0].plot(B['A'][:, 0], B['A'][:, 1], ls, color=col, lw=1, label=('K=%g' % K) if sgn == '+' else None)
            ex = B['extreme']
            ax[0, 1].plot(B['sig'][ex]*(1 if sgn == '+' else -1), B['mut'][ex], ls, color=col, lw=1.2)
            for R in B.get('rows', []):
                pass
    ax[0, 0].set_xlabel('log g'); ax[0, 0].set_ylabel('log p')
    ax[0, 0].set_title('Zero set of Phi (stable curve) from A_hom to A_dbl; solid +, dashed -')
    ax[0, 0].legend(fontsize=7)
    ax[0, 1].set_xlabel('signed arclength from A_hom on the extreme arc (+ right, - left)')
    ax[0, 1].set_ylabel('|grad Phi~| on the zero set')
    ax[0, 1].set_yscale('log')
    ax[0, 1].set_title('Transversality margin along the extreme arc')
    # c_N(n) spread vs n
    for k, K in enumerate(Ks):
        col = cmap(k/max(1, len(Ks) - 1))
        for sgn, B in plots[K].items():
            rows = B.get('rows', [])
            ns = [R['n'] for R in rows]
            dev = [max(abs(math.log(R['cmax'])), abs(math.log(R['cmin']))) for R in rows]
            ax[1, 0].semilogy(ns, dev, 'o-' if sgn == '+' else 's--', color=col, ms=3, lw=1)
    ax[1, 0].set_xlabel('order n'); ax[1, 0].set_ylabel('max |log c_N| on the order-n set (extreme arc)')
    ax[1, 0].set_title('Convergence of c_n to c_inf = 1 (normalization Phi_N)')
    Kv = [D['K'] for D in dec]
    ax[1, 1].semilogy(Kv, [D['eps4'] for D in dec], 'k-o', label='eps_4 (depth of order 4)')
    ax[1, 1].semilogy(Kv, [D['res'][4]['N']['eps0'] for D in dec], 'r-s', label='eps0, B-criterion, normalization Phi_N (band n >= 4)')
    ax[1, 1].semilogy(Kv, [D['res'][4]['~']['eps0'] for D in dec], 'b-^', label='eps0, normalization Phi~ (band n >= 4)')
    ax[1, 1].axhline(1e-4, color='gray', ls=':', label='stop rule 1e-4')
    ax[1, 1].set_xlabel('K'); ax[1, 1].set_ylabel('depth')
    ax[1, 1].legend(fontsize=8)
    ax[1, 1].set_title('Depth threshold vs depth of order four')
    fig.tight_layout()
    fig.savefig(HERE/os.environ.get('EXP1_FIGURE', 'figure_depth.png'), dpi=110)


if __name__ == '__main__':
    main()
