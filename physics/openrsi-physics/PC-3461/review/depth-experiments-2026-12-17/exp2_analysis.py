"""Experiment 2: compare the upper parts of orders 4..12 with the limiting circle; tables and figure.

Reads the fibers written by exp2_upper.py (one exp2_fibers_nXX.npz per order in the scratch
directory) and computes the limit with exp2_limit.py.

Scaled variables (BOUNDED_DEFICIT.md): level tau = b^-2 log(K_*/K), b = 10/(3 l(l+1) - 8),
l = n + 3; profile B = Q/b on the volume interval [-1, 1]; scaled axis slopes sigma = |B_x(+-1)|;
log slope ratio rho = log(sigma_R/sigma_L); fast-mode amplitude h = <eta v> (section 1);
axis values mu = U(+-1).  The limiting fiber at tau > 15/4 is a circle (section 3); in the plane
(|rho|, |h|) the limiting circles are nested, so every point of that quadrant lies on exactly one
of them, at a level tau_inf(|rho|, |h|).

Measures per order n and level tau (each compared with its limit):
  rhoK   |rho| at the two Kerr (affine) vertices of the fiber, mean of the two;
  h0     |h| where the fiber crosses rho = 0 (equal axis slopes), mean of the two arcs;
  sig0   scaled axis slope at those crossings;
  eK     (mu_R - mu_L)/15 at the Kerr vertices (E_1 of eq. (25) in the limit);
  dtau   max over the fiber of |tau_inf(|rho|, |h|) - tau|, the level error in the chart;
  R      dtau/(tau - 15/4), the level error in units of the distance to the only critical level
         of the limit (the seed at 15/4) -- the C^0 part of the transversality test;
  angle  max over the fiber of the angle between the fiber and the limiting level curves in the
         (|rho|/rhoK_inf, |h|/h0_inf) plane -- the C^1 part (the fiber is a radial graph over the
         limit circle while the angle stays below 90 degrees).
Also per order: peak position tau_peak = b^-2 log(K_*/M_n) against 15/4, depths, and
l^9 log(M_n/K_n) at odd n against 21125/108 (HIGH_ORDERS.md eq. (1)).

Writes exp2_peaks.csv, exp2_measures.csv, exp2_fits.csv, exp2_summary.txt and figure_top.png
into this folder.  Run from this folder:
    python3 -B exp2_analysis.py [--scratch DIR]
"""
import argparse
import os
import pathlib
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import exp2_limit as LIM  # noqa: E402

TAU0 = 15 / 4
BLUES = ['#84b9f3', '#6aabf1', '#519ced', '#338ced', '#257de0', '#2370cd', '#1b64be', '#1757ac', '#0f4a96']
CAT = ['#f47230', '#00b894', '#f2a600', '#ee7fac', '#6a4ce2']
INK = '#222222'
MUTED = '#666666'


def core():
    import exp2_core
    return exp2_core


# ----------------------------------------------------------------------------- the limit
def limit_tables(taus, npts=50):
    out = {}
    for tau in taus:
        omega, dmin, dmax, pts = LIM.limit_circle(tau, npts=npts)
        arr = {k: np.array([p[k] for p in pts]) for k in ['rho', 'h', 'sigL', 'sigR', 'muL', 'muR', 'phi']}
        arr['omega'] = omega
        out[tau] = arr
    return out


class LevelChart:
    """tau_inf(|rho|, |h|) from limiting circles on a fine level grid (polar interpolation)."""

    def __init__(self, tmax=75.0, nlev=70, nth=181):
        self.taus = TAU0 + np.exp(np.linspace(np.log(2e-3), np.log(tmax - TAU0), nlev))
        self.th = np.linspace(0, np.pi / 2, nth)
        self.r = np.zeros((nlev, nth))
        self.tab = limit_tables(self.taus, npts=60)
        for i, tau in enumerate(self.taus):
            a = self.tab[tau]
            x, y = np.abs(a['rho']), a['h']
            th = np.arctan2(y, x)
            rr = np.hypot(x, y)
            o = np.argsort(th)
            self.r[i] = np.interp(self.th, th[o], rr[o])
        self.nested = bool(np.all(np.diff(self.r, axis=0) > 0))

    def level(self, rho, h):
        th = np.arctan2(np.abs(h), np.abs(rho))
        rr = np.hypot(rho, h)
        out = np.empty_like(rr)
        for k, (t, r0) in enumerate(zip(th, rr)):
            col = np.array([np.interp(t, self.th, row) for row in self.r])
            lt = np.log(self.taus - TAU0)
            if r0 <= col[0]:
                out[k] = self.taus[0]
            elif r0 >= col[-1]:
                out[k] = np.nan
            else:
                out[k] = TAU0 + np.exp(np.interp(r0, col, lt))
        return out


# ----------------------------------------------------------------------------- per-fiber measures
def crossing_values(s, *vals):
    """Linear interpolation of vals at the sign changes of s along a closed polyline."""
    idx = np.where(np.sign(s[:-1]) * np.sign(s[1:]) < 0)[0]
    res = []
    for i in idx:
        w = s[i] / (s[i] - s[i + 1])
        res.append([v[i] + w * (v[i + 1] - v[i]) for v in vals])
    return np.array(res)


def fiber_measures(X, obs, keys, tau, lim, chart, tau_peak):
    g = lambda k: obs[:, keys.index(k)]
    rho, h, sigL, sigR, muL, muR = g('rho'), g('h'), g('sigL'), g('sigR'), g('muL'), g('muR')
    eL = X[:, 3]
    # Kerr vertices: the start point (eL = 0 exactly) and the interpolated second crossing
    kv = crossing_values(eL[1:], rho[1:], muL[1:], muR[1:])
    kr = [abs(rho[0])] + [abs(v[0]) for v in kv[:1]]
    ek = [abs(muR[0] - muL[0]) / 15] + [abs(v[2] - v[1]) / 15 for v in kv[:1]]
    zc = crossing_values(rho, np.abs(h), 0.5 * (sigL + sigR))
    m = dict(rhoK=np.mean(kr), eK=np.mean(ek),
             h0=np.mean(zc[:, 0]) if len(zc) else np.nan,
             h0_split=(np.max(zc[:, 0]) - np.min(zc[:, 0])) if len(zc) >= 2 else np.nan,
             sig0=np.mean(zc[:, 1]) if len(zc) else np.nan,
             Tdev=np.max(np.abs(g('T') - np.pi)))
    lv = chart.level(rho, h)
    d = lv - tau
    m['dtau'] = np.nanmax(np.abs(d))
    m['dtau_signed'] = d[np.nanargmax(np.abs(d))]
    m['R'] = m['dtau'] / (tau - TAU0) if tau > TAU0 else np.inf
    ts = tau - (tau_peak - TAU0)
    m['dtau_shift'] = np.nanmax(np.abs(lv - ts))
    m['R_shift'] = m['dtau_shift'] / (ts - TAU0)
    # angle between the fiber and the limiting level curves, normalized plane.  The tangent is taken
    # on the unfolded curve (rho, h); the gradient of tau_inf at (|rho|, |h|) is unfolded by the signs.
    a = lim[tau]
    sx, sy = np.max(np.abs(a['rho'])), np.max(a['h'])
    P = np.column_stack([np.abs(rho) / sx, np.abs(h) / sy])
    tvec = np.column_stack([np.gradient(rho / sx), np.gradient(h / sy)])
    eps = 1e-3
    gx = (chart.level((P[:, 0] + eps) * sx, P[:, 1] * sy) - chart.level(np.maximum(P[:, 0] - eps, 0) * sx, P[:, 1] * sy)) \
        / (P[:, 0] + eps - np.maximum(P[:, 0] - eps, 0))
    gy = (chart.level(P[:, 0] * sx, (P[:, 1] + eps) * sy) - chart.level(P[:, 0] * sx, np.maximum(P[:, 1] - eps, 0) * sy)) \
        / (P[:, 1] + eps - np.maximum(P[:, 1] - eps, 0))
    gx, gy = gx * np.sign(rho), gy * np.sign(h)
    gn = np.hypot(gx, gy)
    tn = np.hypot(tvec[:, 0], tvec[:, 1])
    ok = (gn > 0) & (tn > 0) & np.isfinite(gx) & np.isfinite(gy)
    cosang = np.abs(gx * tvec[:, 0] + gy * tvec[:, 1])[ok] / (gn[ok] * tn[ok])
    m['angle'] = float(np.degrees(np.arcsin(np.clip(np.max(cosang), 0, 1)))) if ok.any() else np.nan
    return m


def limit_measures(lim, tau):
    a = lim[tau]
    i0 = int(np.argmin(np.abs(a['phi'])))
    return dict(rhoK=abs(a['rho'][-1]), eK=abs(a['muR'][-1] - a['muL'][-1]) / 15, h0=a['h'][i0],
                sig0=0.5 * (a['sigL'][i0] + a['sigR'][i0]))


def margin(chart, tau):
    """Smallest |grad tau_inf| on the limit circle at tau, in the plane normalized by the circle's own
    half-axes (rhoK_inf, h0_inf): the level change per unit relative displacement."""
    a = chart.tab[min(chart.taus, key=lambda t: abs(t - tau))]
    lim = limit_tables([tau], npts=40)[tau]
    sx, sy = np.max(np.abs(lim['rho'])), np.max(lim['h'])
    x, y = np.abs(lim['rho']) / sx, lim['h'] / sy
    eps = 1e-3
    gx = (chart.level((x + eps) * sx, y * sy) - chart.level((x - eps) * sx, y * sy)) / (2 * eps)
    gy = (chart.level(x * sx, (y + eps) * sy) - chart.level(x * sx, np.maximum(y - eps, 0) * sy)) / \
        (y + eps - np.maximum(y - eps, 0))
    gn = np.hypot(gx, gy)
    return float(np.nanmin(gn))


# ----------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--scratch', default=os.environ.get('EXP2_SCRATCH', 'exp2_scratch'))
    args = ap.parse_args()
    scratch = pathlib.Path(args.scratch).resolve()
    os.environ['EXP2_SCRATCH'] = str(scratch)
    C = core()
    data = {}
    for f in sorted(scratch.glob('exp2_fibers_n*.npz')):
        d = np.load(f)
        data[int(d['n'])] = d
    orders = sorted(data)
    keys = list(data[orders[0]]['keys'])
    all_taus = sorted({float(t) for n in orders for t in data[n]['taus']})
    lim = limit_tables([t for t in all_taus if t > TAU0])
    chart = LevelChart()
    lines = []
    P = lambda s='': lines.append(s)

    # ------------------------------------------------------------------ peaks
    peak_rows = []
    for n in orders:
        od = C.order_data(n)
        b, l, Kn = od['b'], od['l'], od['Kn']
        Mn = float(data[n]['peak'])
        from scipy.optimize import brentq
        t2 = brentq(lambda t: np.log(C.depth(n, C.K_of_tau(n, t))) - np.log(1e-2), 3.0, 400)
        row = dict(n=n, l=l, b=b, K_n=Kn, M_n=Mn, tau_n=C.tau_of_K(n, Kn), tau_peak=C.tau_of_K(n, Mn),
                   offset=TAU0 - C.tau_of_K(n, Mn), eps_Kn=C.depth(n, Kn), eps_peak=C.depth(n, Mn),
                   tau_eps_1e2=t2, l9=(l**9 * np.log(Mn / Kn)) if n % 2 else np.nan)
        peak_rows.append(row)
    with open(HERE / 'exp2_peaks.csv', 'w') as fh:
        cols = list(peak_rows[0])
        fh.write(','.join(cols) + '\n')
        for r in peak_rows:
            fh.write(','.join(f'{r[c]:.17g}' if isinstance(r[c], float) else str(r[c]) for c in cols) + '\n')

    # ------------------------------------------------------------------ measures
    meas = []
    for n in orders:
        tpk = peak_rows[orders.index(n)]['tau_peak']
        for tau in [float(t) for t in data[n]['taus']]:
            if tau <= TAU0:
                continue
            X, obs = data[n][f'X_{tau}'], data[n][f'obs_{tau}']
            m = fiber_measures(X, obs, keys, tau, lim, chart, tpk)
            L = limit_measures(lim, tau)
            row = dict(n=n, tau=tau, eps=C.depth(n, C.K_of_tau(n, tau)), in_upper=int(tau <= peak_rows[orders.index(n)]['tau_eps_1e2'] + 0.01),
                       points=len(X), **{k: m[k] for k in m})
            for k in ['rhoK', 'eK', 'h0', 'sig0']:
                row[k + '_lim'] = L[k]
                row[k + '_rel'] = m[k] / L[k] - 1
            # peak-aligned comparison: limit at the shifted level tau - tau_peak + 15/4
            ts = tau - (tpk - TAU0)
            row['tau_shift'] = ts
            meas.append(row)
    cols = list(meas[0])
    with open(HERE / 'exp2_measures.csv', 'w') as fh:
        fh.write(','.join(cols) + '\n')
        for r in meas:
            fh.write(','.join(f'{r[c]:.6g}' if isinstance(r[c], (float, np.floating)) else str(r[c]) for c in cols) + '\n')

    # ------------------------------------------------------------------ fits
    def series(key, tau, nmin=4):
        ns, vs = [], []
        for r in meas:
            if r['tau'] == tau and r['n'] >= nmin and np.isfinite(r[key]) and abs(r[key]) > 0:
                ns.append(r['n'])
                vs.append(abs(r[key]))
        return np.array(ns), np.array(vs)

    fits = []
    fit_taus = [t for t in [4.5, 6.0, 10.0, 20.0, 35.0, 60.0] if t in all_taus]
    for key in ['rhoK_rel', 'h0_rel', 'sig0_rel', 'eK_rel', 'dtau', 'R', 'R_shift']:
        for tau in fit_taus:
            for par, lab in [(None, 'all'), (0, 'even'), (1, 'odd')]:
                ns, vs = series(key, tau, nmin=5)
                if par is not None:
                    sel = ns % 2 == par
                    ns, vs = ns[sel], vs[sel]
                if len(ns) < 3:
                    continue
                A = np.column_stack([np.ones(len(ns)), -np.log(ns)])
                coef, res, *_ = np.linalg.lstsq(A, np.log(vs), rcond=None)
                bs = np.array([C.order_data(int(k))['b'] for k in ns])
                Ab = np.column_stack([np.ones(len(ns)), np.log(bs)])
                cb, *_ = np.linalg.lstsq(Ab, np.log(vs), rcond=None)
                resid = np.log(vs) - A @ coef
                fits.append(dict(measure=key, tau=tau, orders=lab, n_range=f'{ns.min()}-{ns.max()}',
                                 C=np.exp(coef[0]), p=coef[1], q=cb[1], Cb=np.exp(cb[0]),
                                 rms_log_resid=float(np.sqrt(np.mean(resid**2)))))
    for key in ['offset']:
        ns = np.array([r['n'] for r in peak_rows if r['n'] >= 5])
        vs = np.array([r[key] for r in peak_rows if r['n'] >= 5])
        for par, lab in [(0, 'even'), (1, 'odd')]:
            sel = ns % 2 == par
            A = np.column_stack([np.ones(sel.sum()), -np.log(ns[sel])])
            coef, *_ = np.linalg.lstsq(A, np.log(vs[sel]), rcond=None)
            bs = np.array([C.order_data(int(k))['b'] for k in ns[sel]])
            cb, *_ = np.linalg.lstsq(np.column_stack([np.ones(sel.sum()), np.log(bs)]), np.log(vs[sel]), rcond=None)
            fits.append(dict(measure='peak_offset', tau=np.nan, orders=lab, n_range=f'{ns[sel].min()}-{ns[sel].max()}',
                             C=np.exp(coef[0]), p=coef[1], q=cb[1], Cb=np.exp(cb[0]), rms_log_resid=np.nan))
    with open(HERE / 'exp2_fits.csv', 'w') as fh:
        cols = list(fits[0])
        fh.write(','.join(cols) + '\n')
        for r in fits:
            fh.write(','.join(f'{r[c]:.5g}' if isinstance(r[c], (float, np.floating)) else str(r[c]) for c in cols) + '\n')

    # ------------------------------------------------------------------ summary text
    P('# Experiment 2 summary (generated by exp2_analysis.py)')
    P()
    P(f'Limiting circles nested in the (|rho|, |h|) chart on 3.752 <= tau <= 75: {chart.nested}')
    P()
    P('## Peaks and depths')
    P('| n | K_n | M_n (this run) | tau_n | tau_peak | 15/4 - tau_peak | eps_n(K_n) | eps_n(M_n) | tau at eps_n = 1e-2 | l^9 log(M_n/K_n) |')
    P('|---|---|---|---|---|---|---|---|---|---|')
    for r in peak_rows:
        P(f'| {r["n"]} | {r["K_n"]:.15f} | {r["M_n"]:.17g} | {r["tau_n"]:.5f} | {r["tau_peak"]:.6f} | {r["offset"]:.5f} '
          f'| {r["eps_Kn"]:.4f} | {r["eps_peak"]:.4f} | {r["tau_eps_1e2"]:.2f} | '
          f'{"%.1f" % r["l9"] if np.isfinite(r["l9"]) else "(even: M_n = K_n)"} |')
    P('HIGH_ORDERS.md eq. (1): l^9 log(M_n/K_n) -> 21125/108 = %.2f at odd n.' % (21125 / 108))
    P()
    P('## Transversality margin of the limiting circle')
    P('min |grad tau_inf| on the circle, in the plane normalized by the circle half-axes (rhoK_inf, h0_inf):')
    marg = {}
    for tau in [t for t in all_taus if t > TAU0]:
        marg[tau] = margin(chart, tau)
        P(f'  tau = {tau:6.2f}: margin {marg[tau]:.4g} (level units per unit relative displacement); '
          f'tau - 15/4 = {tau - TAU0:.4g}; rhoK_inf = {lim[tau]["rho"][-1] * -1:.4f}, h0_inf = {lim[tau]["h"][0]:.4f}')
    P()
    P('## Measures (relative errors against the limit at the same tau)')
    P('| n | tau | eps_n | in upper part | rhoK rel | h0 rel | sig0 rel | eK rel | dtau | R = dtau/(tau-15/4) | R peak-aligned | angle (deg) | max|T-pi| |')
    P('|---|---|---|---|---|---|---|---|---|---|---|---|---|')
    for r in meas:
        P(f'| {r["n"]} | {r["tau"]:.2f} | {r["eps"]:.3g} | {r["in_upper"]} | {r["rhoK_rel"]:+.2e} | {r["h0_rel"]:+.2e} '
          f'| {r["sig0_rel"]:+.2e} | {r["eK_rel"]:+.2e} | {r["dtau"]:.3g} | {r["R"]:.3g} | {r["R_shift"]:.3g} | {r["angle"]:.1f} | {r["Tdev"]:.2e} |')
    P()
    P('## Fits |measure| = C n^-p = C_b b_n^q over the orders given')
    P('| measure | tau | orders | n | C | p | q | rms log residual |')
    P('|---|---|---|---|---|---|---|---|')
    for f in fits:
        P(f'| {f["measure"]} | {f["tau"]} | {f["orders"]} | {f["n_range"]} | {f["C"]:.3g} | {f["p"]:.2f} | {f["q"]:.2f} | {f["rms_log_resid"]:.2f} |')
    P()
    # ------------------------------------------------------------------ decision
    P('## Decision data')
    P()
    P('Topological tolerance: R = dtau/(tau - 15/4) < 1/2 (the finite fiber lies between the limiting')
    P('circles at tau -+ (tau - 15/4)/2, which enclose no critical point of the limit) and angle < 45')
    P('degrees (the fiber is a radial graph over the limiting circle), at every computed level from')
    P('tau_lo up to the level where eps_n = 1e-2 (the end of the upper part).')
    P()
    P('| n | tau(eps=1e-2) | levels checked | max R (tau >= 4) | max R peak-aligned (all tau) | max angle | lowest tau_lo that passes |')
    P('|---|---|---|---|---|---|---|')
    passing = {}
    for n in orders:
        t2 = peak_rows[orders.index(n)]['tau_eps_1e2']
        rows = sorted([r for r in meas if r['n'] == n and r['tau'] <= t2 + 0.01], key=lambda r: r['tau'])
        good = [r['R'] < 0.5 and r['angle'] < 45 for r in rows]
        tc = next((rows[k]['tau'] for k in range(len(rows)) if all(good[k:])), None)
        passing[n] = tc
        P(f'| {n} | {t2:.2f} | {len(rows)} (up to {rows[-1]["tau"]:g}) | '
          f'{max(r["R"] for r in rows if r["tau"] >= 4):.3f} | {max(r["R_shift"] for r in rows):.3f} | '
          f'{max(r["angle"] for r in rows):.1f} | {tc} |')
    P()
    for tlo in (3.9, 4.0, 4.5):
        ok = [n for n in orders if passing[n] is not None and passing[n] <= tlo]
        n1 = next((n for n in orders if all(passing[k] is not None and passing[k] <= tlo for k in orders if k >= n)), None)
        P(f'tau_lo = {tlo}: orders passing {ok}; n1 = {n1}')
    P()
    P('Level-error tolerance with a safety factor: max R over the upper part (tau >= 4, unshifted) and over all')
    P('levels (peak-aligned), against thresholds; n1 = smallest order from which every computed order passes.')
    Rmax = {n: max(r['R'] for r in meas if r['n'] == n and 4 <= r['tau'] <= peak_rows[orders.index(n)]['tau_eps_1e2'] + 0.01)
            for n in orders}
    Rsh = {n: max(r['R_shift'] for r in meas if r['n'] == n and r['tau'] <= peak_rows[orders.index(n)]['tau_eps_1e2'] + 0.01)
           for n in orders}
    for thr in (0.5, 0.25, 0.1, 0.05):
        n1a = next((n for n in orders if all(Rmax[k] <= thr for k in orders if k >= n)), None)
        n1b = next((n for n in orders if all(Rsh[k] <= thr for k in orders if k >= n)), None)
        P(f'  R <= {thr}: n1 = {n1a} (tau >= 4, unshifted), n1 = {n1b} (all levels, peak-aligned)')
    for lab, dct in (('unshifted, tau >= 4', Rmax), ('peak-aligned', Rsh)):
        ns = np.array([n for n in orders if n >= 5])
        coef, *_ = np.linalg.lstsq(np.column_stack([np.ones(len(ns)), -np.log(ns)]), np.log([dct[n] for n in ns]), rcond=None)
        P(f'  fit of max R ({lab}), n = 5..{orders[-1]}: {np.exp(coef[0]):.3g} n^-{coef[1]:.2f}; '
          f'predicted n for R = 0.1: {(np.exp(coef[0]) / 0.1)**(1 / coef[1]):.1f}, for R = 0.05: {(np.exp(coef[0]) / 0.05)**(1 / coef[1]):.1f}')
    odd = [r for r in peak_rows if r['n'] % 2]
    if len(odd) >= 3:
        ls = np.array([r['l'] for r in odd], float)
        vs = np.array([r['l9'] for r in odd])
        A2 = np.column_stack([np.ones(len(ls)), 1 / ls])
        c2, *_ = np.linalg.lstsq(A2, vs, rcond=None)
        A3 = np.column_stack([np.ones(len(ls)), 1 / ls, 1 / ls**2])
        c3, *_ = np.linalg.lstsq(A3, vs, rcond=None)
        P(f'  l^9 log(M_n/K_n) at odd n: fit A + B/l gives A = {c2[0]:.1f}; A + B/l + C/l^2 gives A = {c3[0]:.1f} '
          f'(HIGH_ORDERS.md limit 21125/108 = {21125 / 108:.1f})')
    P()
    P('Quantitative tolerance 1%: largest relative deviation of rhoK, h0, sig0, eK over 4.5 <= tau <= tau(eps=1e-2).')
    P()
    P('| n | max |rel| rhoK | h0 | sig0 | eK | worst |')
    P('|---|---|---|---|---|---|')
    worst = {}
    for n in orders:
        t2 = peak_rows[orders.index(n)]['tau_eps_1e2']
        rows = [r for r in meas if r['n'] == n and 4.5 <= r['tau'] <= t2 + 0.01]
        mx = {k: max(abs(r[k + '_rel']) for r in rows) for k in ['rhoK', 'h0', 'sig0', 'eK']}
        worst[n] = max(mx.values())
        P(f'| {n} | {mx["rhoK"]:.2e} | {mx["h0"]:.2e} | {mx["sig0"]:.2e} | {mx["eK"]:.2e} | {worst[n]:.2e} |')
    ns = np.array([n for n in orders if n >= 5])
    ws = np.array([worst[n] for n in ns])
    coef, *_ = np.linalg.lstsq(np.column_stack([np.ones(len(ns)), -np.log(ns)]), np.log(ws), rcond=None)
    Cw, pw = np.exp(coef[0]), coef[1]
    P()
    P(f'Fit of the worst relative deviation, n = 5..{orders[-1]}: {Cw:.3g} n^-{pw:.2f}.')
    for tol in (0.05, 0.02, 0.01, 0.005, 0.001):
        meas_n1 = next((n for n in orders if all(worst[k] <= tol for k in orders if k >= n)), None)
        P(f'  tolerance {tol:g}: n1 = {meas_n1} among computed orders; fit predicts n1 = {(Cw / tol)**(1 / pw):.1f}')
    (HERE / 'exp2_summary.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))

    # ------------------------------------------------------------------ figure
    make_figure(data, orders, keys, lim, meas, peak_rows, fits)


def make_figure(data, orders, keys, lim, meas, peak_rows, fits):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size': 9, 'axes.edgecolor': MUTED, 'axes.labelcolor': INK, 'xtick.color': MUTED,
                         'ytick.color': MUTED, 'axes.spines.top': False, 'axes.spines.right': False})
    fig, ax = plt.subplots(2, 2, figsize=(11, 8.6), dpi=110)
    col = {n: BLUES[k] for k, n in enumerate(range(4, 13))}

    # (a) fibers in the (rho, h) plane at four levels
    a = ax[0, 0]
    show_n = [n for n in (4, 8, 12) if n in orders]
    levels = [t for t in (5.0, 10.0, 20.0, 35.0) if t in lim]
    for tau in levels:
        L = lim[tau]
        r = np.r_[L['rho'][::-1], -L['rho']]          # from one Kerr vertex over h0 to the other
        h = np.r_[L['h'][::-1], L['h']]
        a.plot(r, h, color=INK, lw=1.6, zorder=3)
        a.plot(r, -h, color=INK, lw=1.6, zorder=3)
        a.text(0.02, L['h'][0] + 0.03, f'tau = {tau:g}', color=INK, fontsize=8, ha='left')
        for n in show_n:
            key = f'obs_{tau}'
            if key not in data[n]:
                continue
            o = data[n][key]
            a.plot(o[:, keys.index('rho')], o[:, keys.index('h')], color=col[n], lw=1.0, zorder=2)
    for n in show_n:
        a.plot([], [], color=col[n], lw=1.4, label=f'order {n}')
    a.plot([], [], color=INK, lw=1.6, label='limit (BOUNDED_DEFICIT §3)')
    a.set_xlabel('log slope ratio  rho = log(sigma_R / sigma_L)')
    a.set_ylabel('fast-mode amplitude  h = <eta v>')
    a.set_title('(a) Fibers at fixed scaled level tau', loc='left', fontsize=10, color=INK)
    a.legend(frameon=False, fontsize=8, loc='lower left')

    # (b) the upper part as a disk: h0 and rhoK against tau
    b = ax[0, 1]
    for n in orders:
        rows = sorted([r for r in meas if r['n'] == n], key=lambda r: r['tau'])
        t = [r['tau'] for r in rows]
        b.plot(t, [r['h0'] for r in rows], color=col[n], lw=1.2, marker='o', ms=3)
        tpk = peak_rows[orders.index(n)]['tau_peak']
        b.plot([tpk], [0], marker='o', ms=5, color=col[n], mec='white', mew=1, zorder=4)
        t2 = peak_rows[orders.index(n)]['tau_eps_1e2']
        if t2 <= 62:
            b.plot([t2], [np.interp(t2, t, [r['h0'] for r in rows])], marker='|', ms=10, color=col[n], mew=1.5)
    tl = sorted(lim)
    b.plot([TAU0] + tl, [0] + [lim[t]['h'][0] for t in tl], color=INK, lw=1.8, label='limit')
    b.set_xscale('log')
    from matplotlib.ticker import FixedLocator, NullLocator
    b.xaxis.set_major_locator(FixedLocator([4, 5, 7, 10, 15, 20, 30, 40, 60]))
    b.xaxis.set_minor_locator(NullLocator())
    b.set_xticklabels(['4', '5', '7', '10', '15', '20', '30', '40', '60'])
    b.plot([], [], color=BLUES[0], lw=1.2, marker='o', ms=3, label='order 4')
    b.plot([], [], color=BLUES[-1], lw=1.2, marker='o', ms=3, label='order 12')
    b.set_xlabel('scaled level tau = b^-2 log(K_*/K)   (peak at left, depth decreases to the right)')
    b.set_ylabel('|h| at equal axis slopes (half-width of the fiber)')
    b.set_title('(b) Upper parts n = 4..12 (light to dark) and the limit;\n     dots: peaks, bars: depth eps_n = 1e-2',
                loc='left', fontsize=10, color=INK)
    b.legend(frameon=False, fontsize=8, loc='upper left')

    # (c) convergence: relative errors at tau = 10 against n
    c = ax[1, 0]
    tau_c = 20.0
    labels = {'rhoK_rel': 'rho at Kerr vertex', 'h0_rel': 'h at equal slopes', 'sig0_rel': 'scaled slope at equal slopes',
              'eK_rel': 'axis value jump eK', 'R': 'level error / (tau - 15/4)'}
    for k, (key, lab) in enumerate(labels.items()):
        rows = sorted([r for r in meas if r['tau'] == tau_c], key=lambda r: r['n'])
        ns = np.array([r['n'] for r in rows])
        vs = np.array([abs(r[key]) for r in rows])
        c.plot(ns, vs, color=CAT[k], marker='o', ms=4, lw=1.4, label=lab)
    c.set_xscale('log')
    c.set_yscale('log')
    c.set_xticks(range(4, 13))
    c.set_xticklabels([str(i) for i in range(4, 13)])
    c.set_xlabel('order n')
    c.set_ylabel(f'|relative deviation from the limit| at tau = {tau_c:g}')
    c.set_title(f'(c) Convergence to the limit at tau = {tau_c:g}', loc='left', fontsize=10, color=INK)
    c.legend(frameon=False, fontsize=8)

    # (d) level error ratio R against tau for each order, and the peak offset
    d = ax[1, 1]
    for n in orders:
        rows = sorted([r for r in meas if r['n'] == n], key=lambda r: r['tau'])
        d.plot([r['tau'] - TAU0 for r in rows], [r['R'] for r in rows], color=col[n], lw=1.2, marker='o', ms=3)
    d.axhline(0.5, color=MUTED, lw=1, ls='--')
    d.text(0.012, 0.56, 'tolerance R = 1/2', color=MUTED, fontsize=8)
    d.set_xscale('log')
    d.set_yscale('log')
    d.set_xlabel('tau - 15/4')
    d.set_ylabel('R = max level error / (tau - 15/4)')
    d.set_title('(d) Level error in units of the distance to the critical level\n     (colours as in (b); dashed: tolerance 1/2)', loc='left', fontsize=10, color=INK)
    fig.tight_layout()
    fig.savefig(HERE / 'figure_top.png', dpi=110)


if __name__ == '__main__':
    main()
