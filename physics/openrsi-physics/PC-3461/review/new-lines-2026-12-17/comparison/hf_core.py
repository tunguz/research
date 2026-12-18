"""Matched-time variations of the Liouville potential along rays, and Hellmann-Feynman integrals. FLOATING POINT.

For a sample point rho on a ray (direction e in the scaled frame of the radial-phase study) three dense shots are
taken, at rho and rho +- h, on the same absolute grid in proper distance s. For each time variable tau (README
section 3) the matched variation

    calV(s) = T^2 (d_rho F|_s + F_s xi),   F = (V + lambda - T''/(2T) + (3/4)(T'/T)^2)/T^2,   xi = -d_rho tau|_s/T

is formed on the central shot (T = tau_s); calV >= 0 pointwise together with a boundary term of the right sign
would be a Sturm comparison along the ray. The Hellmann-Feynman identity

    d_rho lambda_n * int Y_n^2 ds = - int calV Y_n^2 ds - Bd,    Bd = Y_n(S)^2 T(S) d_rho beta_t,
    beta_t = beta/T(S) + T'(S)/(2 T(S)^2),  beta = 40 + 320/h_R,

holds for every admissible time (identical left-hand side), and is checked against finite differences of lambda_n.
For the left-anchored proper distance 'sL' (xi = 0, moving cut) the boundary term is the Hadamard form
Bd = Y(S)^2 [d beta + (V(S) + lambda + beta^2) d S].
"""
import math

import numpy as np

import hf_lib as H

TIMES = ('sL', 'sR', 'dil', 'vol', 'rt', 'pass05', 'pass20')


def _dist2(C, gam, m):
    """squared scaled distance to E+ as a series (n, NOUT)"""
    one = H.sconst(1.0, H.NOUT, C[:, H.IR])
    dr = (C[:, H.IR] - 2*gam*one)/(2*gam)
    dG = (C[:, H.IG] - m*one)/m
    dA = C[:, H.IA]/m
    du = C[:, H.IU]/m
    dv = C[:, H.IV]/(10*m)
    return sum(H.smul(z, z) for z in (dr, dG, dA, du, dv))


def _cumint(D, w):
    """tau-like cumulative integral of a series w on the grid: values at the grid points, and the total to S."""
    n = len(D.s)
    ds = D.ds
    half = 0.5*ds
    # integral over [s_j, s_j + ds/2] from the left series and [s_{j+1} - ds/2, s_{j+1}] from the right series
    k = np.arange(w.shape[1])
    right = (w*(half**(k + 1)/(k + 1))).sum(axis=1)                  # int_0^{h/2} w_j(t) dt
    left = (w*((-1)**k*half**(k + 1)/(k + 1))).sum(axis=1)           # int_{-h/2}^0 w_{j+1}(t) dt
    seg = right[:-1] + left[1:]
    cum = np.concatenate([[0.0], np.cumsum(seg)])
    start = D.s[0]*w[0, 0]                                           # int_0^{s_first} w ~ s_first * w (w ~ 1 there)
    cum = cum + start
    tS = D.S - D.s[-1]
    tail = (w[-1]*(tS**(k + 1)/(k + 1))).sum()
    return cum, cum[-1] + tail


def time_series(D, name, lam, gam, m):
    """tau on the grid, T = tau_s series, F series (value and s-derivative), T(S), T'(S); None if invalid."""
    C = D.C
    V = H.V_series(C)
    V[:, 0] += lam
    n = len(D.s)
    one = H.sconst(1.0, H.NOUT, C[:, H.IR])
    if name in ('sL', 'sR'):
        T = one.copy()
        tau = D.s.copy() if name == 'sL' else D.s - D.S
    elif name == 'dil':
        T = one/D.S
        tau = D.s/D.S
    elif name == 'vol':
        X = D.meta[11]
        T = C[:, H.IQ]/X
        tau = C[:, H.IX, 0]/X
    elif name == 'rt':
        r = C[:, H.IR]
        rp = H.sder(r)                                   # len NOUT-1
        g2 = H.strunc(H.smul(r, r), H.NOUT - 1)/4
        T = -H.sdiv(rp/2, H.strunc(one, H.NOUT - 1) + g2)/math.pi
        if np.any(T[:, 0] <= 0):
            return None
        tau = 0.5 - np.arctan(r[:, 0]/2)/math.pi
    elif name.startswith('pass'):
        d0 = float(name[4:])/100
        d2 = _dist2(C, gam, m)
        w = H.sdiv(d2, d2 + d0**2*one)
        cum, W = _cumint(D, w)
        T = w/W
        tau = cum/W
    else:
        raise ValueError(name)
    L = T.shape[1]
    Tp = H.sder(T)
    Tpp = H.sder(Tp)
    L2 = Tpp.shape[1]
    Ti = H.sinv(H.strunc(T, L2))
    VT = H.strunc(V, L2) - 0.5*H.smul(H.strunc(Tpp, L2), Ti) + 0.75*H.smul(H.smul(H.strunc(Tp, L2), Ti),
                                                                           H.smul(H.strunc(Tp, L2), Ti))
    F = H.smul(VT, H.smul(Ti, Ti))
    tS = D.S - D.s[-1]
    TS = H.seval(T[-1], tS)
    TpS = H.seval(Tp[-1], tS)
    return dict(tau=tau, T=T[:, 0], F=F[:, 0], Fs=F[:, 1], TS=TS, TpS=TpS)


def boundary_beta(D, ts):
    return D.beta/ts['TS'] + ts['TpS']/(2*ts['TS']**2)


def VS_of(D):
    G = D.meta[14]
    return 35/2*G - 2.5 - 35/16*1024.0


def common(Ds):
    j0 = max(D.j0 for D in Ds)
    j1 = min(D.j0 + len(D.s) - 1 for D in Ds)
    return j0, j1


def variation(K, base_hi, dA, rho, h, ns=(), want_fd=False, times=TIMES, ds=0.01, times_hf=None):
    """All quantities at one sample. dA: direction in A (per unit rho). Returns a dict (or None)."""
    m, gam, om, AK = H.constants(K)
    lo = (rho*dA[0], rho*dA[1])
    D0 = H.Dense(base_hi, lo, K, ds=ds)
    if not D0.ok:
        return None
    # eigenvalues and eigenfunctions on the central shot (the library keeps the last shot)
    eigs = {}
    for n in ns:
        lam = H.eig(D0, n)
        if not np.isfinite(lam):
            continue
        Y, YS, YpS, Ichk = H.eigfun(D0, lam)
        eigs[n] = dict(lam=lam, Y=Y, YS=YS, YpS=YpS, Ichk=Ichk)
    Dp = H.Dense(base_hi, ((rho + h)*dA[0], (rho + h)*dA[1]), K, ds=ds)
    if want_fd and Dp.ok:
        for n in eigs:
            eigs[n]['lp'] = H.eig(Dp, n, lam0=eigs[n]['lam'])
    Dm = H.Dense(base_hi, ((rho - h)*dA[0], (rho - h)*dA[1]), K, ds=ds)
    if want_fd and Dm.ok:
        for n in eigs:
            eigs[n]['lm'] = H.eig(Dm, n, lam0=eigs[n]['lam'])
    if not (Dp.ok and Dm.ok):
        return None
    j0, j1 = common((D0, Dp, Dm))
    sl0 = slice(j0 - D0.j0, j1 - D0.j0 + 1)
    slp = slice(j0 - Dp.j0, j1 - Dp.j0 + 1)
    slm = slice(j0 - Dm.j0, j1 - Dm.j0 + 1)
    s = D0.s[sl0]
    dS = (Dp.S - Dm.S)/(2*h)
    dbeta = (Dp.beta - Dm.beta)/(2*h)
    C0 = D0.C[sl0]
    V0 = H.V_series(C0)
    res = dict(rho=rho, h=h, S=D0.S, dS=dS, beta=D0.beta, dbeta=dbeta, I0=D0.I0, s=s, r=C0[:, H.IR, 0],
               rprime=C0[:, H.IR, 1], G=C0[:, H.IG, 0], V=V0[:, 0],
               dist=np.sqrt(_dist2(C0, gam, m)[:, 0]), times={}, eigs={})
    # the lambda-independent variation (lambda = 0) for the pointwise test, plus one per eigenvalue for HF
    lams = [0.0] + [eigs[n]['lam'] for n in sorted(eigs)]
    if times_hf is None:
        times_hf = times
    for name in times:
        per = []
        for lam in (lams if name in times_hf else lams[:1]):
            t0 = time_series(D0, name, lam, gam, m)
            tp = time_series(Dp, name, lam, gam, m)
            tm = time_series(Dm, name, lam, gam, m)
            if t0 is None or tp is None or tm is None:
                per = None
                break
            dF = (tp['F'][slp] - tm['F'][slm])/(2*h)
            dtau = (tp['tau'][slp] - tm['tau'][slm])/(2*h)
            T = t0['T'][sl0]
            xi = -dtau/T
            calV = T**2*(dF + t0['Fs'][sl0]*xi)
            if name == 'sL':
                bd_coef = dbeta + (VS_of(D0) + lam + D0.beta**2)*dS     # times Y(S)^2
            else:
                bt_p, bt_m = boundary_beta(Dp, tp), boundary_beta(Dm, tm)
                bd_coef = t0['TS']*(bt_p - bt_m)/(2*h)                   # times Y(S)^2
            per.append(dict(calV=calV, xi=xi, bd=bd_coef))
        res['times'][name] = per
    for k, n in enumerate(sorted(eigs)):
        e = eigs[n]
        Y = e['Y'][sl0]
        nY = H.simpson(Y**2, ds)
        out = dict(lam=e['lam'], nY=nY, YS2=e['YS']**2/nY, Ichk=e['Ichk'])
        if 'lp' in e and 'lm' in e:
            out['fd'] = (e['lp'] - e['lm'])/(2*h)
        hf = {}
        for name in times:
            per = res['times'][name]
            if per is None or len(per) < 2:
                continue
            calV = per[k + 1]['calV']
            I_all = H.simpson(calV*Y**2, ds)/nY
            I_neg = H.simpson(np.minimum(calV, 0)*Y**2, ds)/nY
            bd = per[k + 1]['bd']*e['YS']**2/nY
            hf[name] = dict(dlam=-I_all - bd, Ineg=I_neg, Ipos=I_all - I_neg, bd=bd)
        out['hf'] = hf
        out['Y'] = Y
        res['eigs'][n] = out
    return res
