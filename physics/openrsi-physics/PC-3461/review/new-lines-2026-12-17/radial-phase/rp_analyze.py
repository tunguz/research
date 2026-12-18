"""Radial phase study, pass 2: margins, integer crossings, end asymptotics and box estimates. FLOATING POINT.

Reads SCRATCH/data/rays_K<K>_<centre>_f<f>.npz (rp_rays.py) and writes, into OUT:
  rp_margins_f<f>.txt   one row per level (centre c and centre c*), see the header of the file;
  rp_ends_f<f>.txt      end asymptotics: (R - r) dTheta/dr / (omega/(pi gamma)) by depth bins, and the
                        quadratic model at the centre;
  rp_integer_f<f>.txt   integer-level crossings: orientation and normalized margin, by level;
  rp_boxes_f<f>.txt     box-size estimates for a certified version;
  SCRATCH/an/rp_summary_f<f>.npz   arrays for the figure (not in OUT: bulk data).

Normalized margin.  On a ray, let r_k be the crossing of the integer level k (Theta = k).  For a sample r with
Theta(r) in [k, k + 1) put Delta(r) = r_{k+1} - r_k, the length of the unit phase step that contains r (for the
lowest step [Theta_c, first integer) the centre plays the role of r_k).  The normalized margin is
    eta(r) = dTheta/dr (r) * Delta(r),
i.e. the local slope divided by the mean slope over the unit step that contains r.  eta = 1 for a phase that
grows uniformly between consecutive orders; it is unit-free and comparable across depth and K.

Run:  python3 rp_analyze.py SCRATCH OUT F
"""
import glob
import math
import pathlib
import sys

import numpy as np

SCRATCH = pathlib.Path(sys.argv[1])
OUT = pathlib.Path(sys.argv[2])
F = float(sys.argv[3])
OUT.mkdir(parents=True, exist_ok=True)

COL = dict(rho=0, r=1, th=2, D=3, err=4, d2=5, I=6, thR=7, Imid=8, c2=9, nsign=10, side=11, st=12, rm=13, Gm=14)


def load(centre):
    fs = glob.glob(str(SCRATCH / 'data' / ('rays_K*_%s_f%.2f.npz' % (centre, F))))
    ds = [dict(np.load(f, allow_pickle=True)) for f in fs]
    ds.sort(key=lambda d: float(d['K']))
    return ds


def crossings_from_samples(r, th, lev):
    """r of the first upward crossing of `lev` by linear interpolation (samples sorted in r)."""
    s = np.where((th[:-1] < lev) & (th[1:] >= lev))[0]
    if len(s) == 0:
        return np.nan
    i = s[0]
    w = (lev - th[i])/(th[i + 1] - th[i])
    return r[i] + w*(r[i + 1] - r[i])


def resolved(rows):
    """samples whose finite-difference derivative is resolved (error estimate <= 20 % of the value)."""
    return rows[:, COL['err']] <= 0.2*np.abs(rows[:, COL['D']])


def ray_margin(rows, Tc):
    """eta at every valid, resolved sample with Theta > Tc; returns (eta array aligned with rows, mask)."""
    ok = (rows[:, COL['side']] == -1) & (rows[:, COL['st']] == 1) & np.isfinite(rows[:, COL['th']])
    ok_all = ok.copy()
    ok = ok & resolved(rows)
    r, th, D = rows[:, COL['r']], rows[:, COL['th']], rows[:, COL['D']]
    eta = np.full(len(rows), np.nan)
    if ok.sum() < 3:
        return eta, ok
    rr, tt = r[ok_all], th[ok_all]
    kmin = int(math.floor(Tc)) + 1
    kmax = int(math.floor(np.nanmax(tt)))
    cross = {}
    for k in range(kmin, kmax + 1):
        cross[k] = crossings_from_samples(rr, tt, k)
    for i in np.where(ok)[0]:
        if th[i] <= Tc:
            continue
        k = int(math.floor(th[i]))
        lo = 0.0 if k < kmin else cross.get(k, np.nan)
        hi = cross.get(k + 1, np.nan)
        if np.isfinite(lo) and np.isfinite(hi) and hi > lo:
            eta[i] = D[i]*(hi - lo)
    return eta, ok


def classify(d, i, rho, th):
    """location class of a sample: centre / curve / A_dbl / bulk."""
    g, om = float(d['gam']), float(d['om'])
    eps = math.exp(-math.pi*g*th/om)
    da = abs((float(d['ang'][i]) - float(d['adbl']) + math.pi) % (2*math.pi) - math.pi)
    where = []
    if rho < 0.1:
        where.append('centre')
    if eps < 1e-3:
        where.append('curve')
    if da < 0.3 or int(d['tag'][i]) == 1:
        where.append('A_dbl(%.2frad)' % da)
    if not where:
        where.append('bulk')
    return '+'.join(where)


def analyse_level(d, centre):
    K = float(d['K'])
    g, om = float(d['gam']), float(d['om'])
    Tc = float(d['Tc']) if centre == 'c' else float(d['Ts'])
    rows = d['rows']
    nr = rows.shape[0]
    res = dict(K=K, gam=g, Tc=Tc, N=int(math.floor(Tc)), nr=nr)
    res['grad_c'] = float(np.linalg.norm(d['gc']))
    res['Ts'] = float(d['Ts'])
    res['dip'] = float(d['Tc']) - float(d['Ts'])
    Rm = np.nanmean(d['R'])
    res['Rmean'] = Rm
    res['cstar_off'] = float(np.linalg.norm(d['Xs'] - d['Xc']))/Rm
    n_invalid = 0
    n_unres = 0
    unres_rays = 0
    any_neg = 0
    neg_above = 0
    neg_above_list = []
    bowl = []
    eta_all = []
    minima = []
    box_info = []
    for i in range(nr):
        rw = rows[i]
        rw = rw[np.isfinite(rw[:, 0])]
        if len(rw) == 0:
            continue
        valid = (rw[:, COL['side']] == -1) & (rw[:, COL['st']] == 1)
        if not valid.all():
            n_invalid += 1
        D = rw[:, COL['D']]
        th = rw[:, COL['th']]
        rs = resolved(rw)
        if np.any(valid & ~rs):
            unres_rays += 1
            n_unres += int(np.sum(valid & ~rs))
        valid = valid & rs
        if np.any(D[valid] <= 0):
            any_neg += 1
        bad = valid & (D <= 0) & (th > Tc + 1e-9)
        if bad.any():
            neg_above += 1
            j = np.where(bad)[0]
            neg_above_list.append((i, float(d['ang'][i]), rw[j, 0].min(), rw[j, 0].max(), th[j].min(), th[j].max(),
                                   D[j].min()))
        # bowl ratio below the lowest order present: beta = r D / (2 (Theta - Tc)); = 1 for a pure quadratic bowl,
        # >= 1/2 wherever the quadratic model at the centre holds and Theta > Tc
        nb = valid & (th > Tc + 1e-3) & (th <= math.floor(Tc) + 1)
        for k in np.where(nb)[0]:
            bowl.append((rw[k, 1]*D[k]/(2*(th[k] - Tc)), th[k], rw[k, 0], i))
        eta, ok = ray_margin(rw, Tc)
        for k in np.where(np.isfinite(eta))[0]:
            eta_all.append((eta[k], th[k], rw[k, 0], i))
            # box-size data: radial length over which D stays positive, relative to R
            d2 = rw[k, COL['d2']]
            lr = abs(D[k]/d2)/float(d['R'][i]) if d2 != 0 else np.inf
            box_info.append((i, rw[k, 0], th[k], D[k], lr, float(d['R'][i])))
    E = np.array(eta_all) if eta_all else np.zeros((0, 4))
    res['n_invalid'] = n_invalid
    if bowl:
        B = np.array(bowl)
        j = int(np.argmin(B[:, 0]))
        res['beta_min'] = float(B[j, 0])
        res['loc_beta'] = (float(B[j, 2]), float(B[j, 1]), classify(d, int(B[j, 3]), B[j, 2], B[j, 1]))
    else:
        res['beta_min'] = np.nan
        res['loc_beta'] = None
    res['n_unres'] = n_unres
    res['unres_rays'] = unres_rays
    res['frac_any_neg'] = any_neg/nr
    res['neg_above'] = neg_above
    res['neg_above_list'] = neg_above_list
    for name, lo in [('all', Tc + 1e-9), ('d05', Tc + 0.05), ('N1', math.floor(Tc) + 1.0)]:
        sel = E[:, 1] >= lo if len(E) else np.zeros(0, bool)
        if sel.any():
            j = np.argmin(np.where(sel, E[:, 0], np.inf))
            res['eta_' + name] = float(E[j, 0])
            res['loc_' + name] = (float(E[j, 2]), float(E[j, 1]), classify(d, int(E[j, 3]), E[j, 2], E[j, 1]))
        else:
            res['eta_' + name] = np.nan
            res['loc_' + name] = None
    # bulk margin (rho in [0.1, 1) and depth >= 1e-3) and deep margin (depth < 1e-3)
    if len(E):
        eps = np.exp(-math.pi*g*E[:, 1]/om)
        for name, sel in [('bulk', (E[:, 2] >= 0.1) & (eps >= 1e-3) & (E[:, 1] >= Tc + 0.05)),
                          ('deep', eps < 1e-3)]:
            if sel.any():
                j = np.argmin(np.where(sel, E[:, 0], np.inf))
                res['eta_' + name] = float(E[j, 0])
                res['loc_' + name] = (float(E[j, 2]), float(E[j, 1]), classify(d, int(E[j, 3]), E[j, 2], E[j, 1]))
            else:
                res['eta_' + name] = np.nan
                res['loc_' + name] = None
    # integer crossings (refined)
    ints = d['ints']
    if len(ints):
        ures = ints[:, 5] > 0.2*np.abs(ints[:, 4])
        res['int_unres'] = int(np.sum(ures))
        ints = ints[~ures]
    if len(ints):
        res['n_int'] = len(ints)
        res['int_neg'] = int(np.sum(ints[:, 4] <= 0))
        res['int_multi'] = int(np.sum(ints[:, 6] != 1))
        # normalized margin at integer crossings: D * (r_{k+1} - r_{k-1})/2 from the refined crossings
        etas = []
        for i in np.unique(ints[:, 0]).astype(int):
            q = ints[ints[:, 0] == i]
            q = q[np.argsort(q[:, 1])]
            levs, rs, Ds = q[:, 1], q[:, 2], q[:, 4]
            for k in range(len(q)):
                lo = rs[k - 1] if k > 0 and levs[k - 1] == levs[k] - 1 else (0.0 if k == 0 else np.nan)
                hi = rs[k + 1] if k + 1 < len(q) and levs[k + 1] == levs[k] + 1 else np.nan
                if np.isfinite(lo) and np.isfinite(hi):
                    etas.append((Ds[k]*(hi - lo)/2, levs[k], q[k, 3], i))
        etas = np.array(etas)
        if len(etas):
            j = np.argmin(etas[:, 0])
            res['eta_int'] = float(etas[j, 0])
            res['loc_int'] = (float(etas[j, 2]), float(etas[j, 1]), classify(d, int(etas[j, 3]), etas[j, 2], etas[j, 1]))
            lowest = etas[etas[:, 1] == etas[:, 1].min()]
            res['eta_int_lowest'] = float(lowest[:, 0].min())
            res['lev_lowest'] = int(etas[:, 1].min())
            res['per_level'] = [(int(lv), float(np.nanmin(etas[etas[:, 1] == lv, 0]))) for lv in np.unique(etas[:, 1])]
        else:
            res['eta_int'] = np.nan
            res['loc_int'] = None
    else:
        res['n_int'] = 0
    res['E'] = E
    res['box'] = np.array(box_info)
    return res


def ends(d):
    """near-curve ratio by depth bins and the centre quadratic model check."""
    g, om = float(d['gam']), float(d['om'])
    a = om/(math.pi*g)
    rows, R = d['rows'], d['R']
    V = []
    for i in range(rows.shape[0]):
        rw = rows[i]
        rw = rw[np.isfinite(rw[:, 0])]
        da = abs((float(d['ang'][i]) - float(d['adbl']) + math.pi) % (2*math.pi) - math.pi)
        sel = (rw[:, 0] > 0.95) & (rw[:, COL['side']] == -1) & resolved(rw) & (da > 0.3)
        A = (R[i] - rw[sel, 1])*rw[sel, 3]/a
        eps = np.exp(-math.pi*g*rw[sel, 2]/om)
        V.append(np.c_[eps, A, np.full(sel.sum(), i)])
    V = np.vstack(V)
    bins = []
    for e in range(1, 11):
        lo, hi = 10.0**(-e), 10.0**(-e + 1)
        s = (V[:, 0] >= lo) & (V[:, 0] < hi)
        if s.sum() > 5:
            bins.append((lo, hi, int(s.sum()), float(np.percentile(V[s, 1], 1)), float(np.percentile(V[s, 1], 99))))
    lam = math.sqrt(10*float(d['m']))/om
    kappa = lam
    # centre: D(r) against the quadratic model D = g.e + r e.H.e (scaled units)
    gc, Hc = d['gc'], d['Hc']
    errs = []
    for i in range(rows.shape[0]):
        rw = rows[i]
        rw = rw[np.isfinite(rw[:, 0])]
        e = np.array([math.cos(d['ang'][i]), math.sin(d['ang'][i])])
        sel = rw[:, 0] < 0.02
        for q in rw[sel]:
            model = gc @ e + q[1]*(e @ Hc @ e)
            scale = abs(gc @ e) + q[1]*abs(e @ Hc @ e)
            errs.append((q[0], abs(q[3] - model)/scale, q[1]))
    errs = np.array(errs)
    cen = []
    for lo, hi in [(1e-4, 1e-3), (1e-3, 3e-3), (3e-3, 1e-2), (1e-2, 2e-2)]:
        s = (errs[:, 0] >= lo) & (errs[:, 0] < hi)
        if s.any():
            cen.append((lo, hi, float(np.median(errs[s, 1])), float(errs[s, 1].max())))
    return bins, kappa, cen


def fmt_loc(loc):
    if loc is None:
        return '-'
    return 'rho=%.3g Th=%.3f %s' % loc


def main():
    lines = []
    ints_lines = []
    end_lines = []
    box_lines = []
    summ = {}
    for centre in ('c', 'cstar'):
        ds = load(centre)
        for d in ds:
            res = analyse_level(d, centre)
            K = res['K']
            summ['%s_%.10g' % (centre, K)] = res['E']
            lines.append((centre, res))
            if centre == 'c':
                bins, kappa, cen = ends(d)
                end_lines.append((K, res['gam'], bins, kappa, cen))
                box_lines.append((K, res['gam'], res['box']))
    # ------------------------------------------------------------------ margins table
    with open(OUT / ('rp_margins_f%.2f.txt' % F), 'w') as f:
        f.write('# Radial phase margins, mid-section fraction f = %.2f, frame 1 (Pruefer). FLOATING POINT.\n' % F)
        f.write('# eta = dTheta/dr * (length of the unit phase step containing the point); eta_all: all levels\n'
                '# above the centre value Theta_c; eta_d05: levels >= Theta_c + 0.05; eta_N1: levels >= N + 1 (lowest\n'
                '# order present); eta_bulk: r/R >= 0.1, depth >= 1e-3, level >= Theta_c + 0.05; eta_deep: depth < 1e-3;\n'
                '# eta_int: refined integer crossings, D * (r_{k+1} - r_{k-1})/2.  any_neg: fraction of rays with\n'
                '# dTheta/dr <= 0 somewhere (the dip below Theta_c); neg_above: rays with dTheta/dr <= 0 at a level\n'
                '# above Theta_c; invalid: rays with a sample off the return side (not star-shaped); unresolved: samples whose\n'
                '# finite-difference error estimate exceeds 20 %% of dTheta/dr (rays grazing A_dbl), excluded from eta and\n'
                '# from any_neg/neg_above, and re-examined without derivatives by rp_dbl.py.  beta_min: min over samples with\n'
                '# Theta_c < Theta <= N + 1 (below the lowest order) of the bowl ratio r dTheta/dr / (2 (Theta - Theta_c)),\n'
                '# which is 1 for a quadratic bowl and >= 1/2 wherever the quadratic model at c holds.\n')
        for centre, res in lines:
            f.write('%-5s K=%.10g gam=%.3f Tc=%.5f |grad_c|=%.3e dip=%.2e c*off/R=%.3f invalid=%d '
                    'unresolved=%d samples on %d rays (int crossings %d) any_neg=%.3f '
                    'neg_above=%d eta_all=%.3g eta_d05=%.3g eta_N1=%.3g eta_bulk=%.3g eta_deep=%.3g eta_int=%.3g '
                    'int_neg=%s int_multi=%s n_int=%d beta_min=%.3g\n'
                    % (centre, res['K'], res['gam'], res['Tc'], res['grad_c'], res['dip'], res['cstar_off'],
                       res['n_invalid'], res['n_unres'], res['unres_rays'], res.get('int_unres', 0), res['frac_any_neg'], res['neg_above'], res['eta_all'], res['eta_d05'],
                       res['eta_N1'], res.get('eta_bulk', np.nan), res.get('eta_deep', np.nan),
                       res.get('eta_int', np.nan), res.get('int_neg', '-'), res.get('int_multi', '-'), res['n_int'],
                       res['beta_min']))
            f.write('      where: all: %s | d05: %s | N1: %s | bulk: %s | int: %s | beta: %s\n'
                    % (fmt_loc(res['loc_all']), fmt_loc(res['loc_d05']), fmt_loc(res['loc_N1']),
                       fmt_loc(res.get('loc_bulk')), fmt_loc(res.get('loc_int')), fmt_loc(res.get('loc_beta'))))
            for q in res['neg_above_list'][:8]:
                f.write('      NEG above Theta_c: ray %d ang %.4f rho %.4f-%.4f Theta %.4f-%.4f min D %.3e\n' % q)
    # ------------------------------------------------------------------ ends
    with open(OUT / ('rp_ends_f%.2f.txt' % F), 'w') as f:
        f.write('# End asymptotics, f = %.2f. FLOATING POINT.\n' % F)
        f.write('# Near the stable curve: A = (R - r) dTheta/dr / (omega/(pi gamma)), all rays except those grazing A_dbl\n'
                '#   (FD error <= 20 %); predicted to lie in [1/lambda, lambda], lambda = sqrt(10 m)/omega (frame 1 ripple,\n'
                '#   see rp_deepend); per depth bin eps in [lo, hi): count, 1st and 99th percentile of A.\n'
                '# Near the centre: |D - (g.e + r e.H.e)| / (|g.e| + r |e.H.e|) per bin of r/R: median, max.\n')
        for K, g, bins, kappa, cen in end_lines:
            f.write('K=%.10g gam=%.3f band [1/lambda, lambda] = [%.4f, %.4f]\n' % (K, g, 1/kappa, kappa))
            for b in bins:
                f.write('   eps [%.0e,%.0e) n=%5d A p1=%.4f p99=%.4f\n' % b)
            for c in cen:
                f.write('   centre rho [%.0e,%.0e) median rel err %.2e, max %.2e\n' % c)
    # ------------------------------------------------------------------ boxes
    with open(OUT / ('rp_boxes_f%.2f.txt' % F), 'w') as f:
        f.write('# Radial box-size proxy l_r = (dTheta/dr)/|d2Theta/dr2| / R, at samples with Theta > Theta_c + 0.05\n'
                '# and depth >= 1e-3 (the bulk, the part a certified computation would cover). Quantiles over all\n'
                '# samples of the level, and the number of radial boxes per ray if each box has width l_r/4.\n')
        for K, g, B in box_lines:
            if len(B) == 0:
                continue
            om = 0.5*math.sqrt(25 - 35*(1 + g*g)/3)
            eps = np.exp(-math.pi*g*B[:, 2]/om)
            s = eps >= 1e-3
            lr = B[s, 4]
            rho = B[s, 1]
            # boxes per ray: integrate 4/l_r d(rho) along each ray
            nb = []
            for i in np.unique(B[s, 0]).astype(int):
                q = s & (B[:, 0] == i)
                rr = B[q, 1]
                ll = B[q, 4]
                o = np.argsort(rr)
                rr, ll = rr[o], ll[o]
                if len(rr) > 2:
                    nb.append(np.trapezoid(4/np.maximum(ll, 1e-12), rr))
            f.write('K=%.10g gam=%.3f l_r quantiles 1%%=%.3g 10%%=%.3g 50%%=%.3g ; radial boxes per ray: median %.0f, max %.0f\n'
                    % (K, g, np.percentile(lr, 1), np.percentile(lr, 10), np.percentile(lr, 50),
                       np.median(nb) if nb else np.nan, np.max(nb) if nb else np.nan))
    (SCRATCH / 'an').mkdir(exist_ok=True)
    np.savez_compressed(SCRATCH / 'an' / ('rp_summary_f%.2f.npz' % F), **{k: v for k, v in summ.items()})
    # ------------------------------------------------------------------ integer levels
    with open(OUT / ('rp_integer_f%.2f.txt' % F), 'w') as f:
        f.write('# Integer levels Theta = n + 1 (the order-n sets) along rays, f = %.2f. FLOATING POINT.\n' % F)
        f.write('# Every crossing with depth >= 1e-6 was located by regula falsi; D = dTheta/dr there (Richardson).\n'
                '# cross: number of refined crossings; neg: crossings with D <= 0; multi: (ray, level) pairs with more than\n'
                '# one sample bracket (a second crossing); then per level n+1: min over rays of eta_int = D (r_{n+2} - r_n)/2.\n')
        for centre, res in lines:
            if 'per_level' not in res:
                continue
            pl = res['per_level']
            f.write('%-5s K=%.10g gam=%.3f Tc=%.5f cross=%d unresolved=%d neg=%d multi=%d  '
                    % (centre, res['K'], res['gam'], res['Tc'], res['n_int'], res.get('int_unres', 0),
                       res.get('int_neg', 0), res.get('int_multi', 0)))
            f.write(' '.join('[%d: %.3g]' % (lv, v) for lv, v in pl[:6]))
            if len(pl) > 6:
                f.write(' ... deeper levels min %.3g' % min(v for lv, v in pl[6:]))
            f.write('\n')
    print('wrote', OUT)


if __name__ == '__main__':
    main()
