"""Experiment 2: the upper parts of orders 4..12 near K_* = 32/729, by two-sided shooting.

What it computes, for each order n (l = n + 3, b = 10/(3 l(l+1) - 8)):
  * the Kerr resonance curve of order n (divided variables, e = 0) from the homogeneous seed at
    K_n down to the lowest requested level;
  * for odd n, the reflection-symmetric branch from the seed and its maximum of K (the peak C_n
    of ODD_PEAKS.md); for even n the peak is the homogeneous seed, M_n = K_n (FINITE_EVEN.md),
    which is checked here only through the shrinking of the fibers;
  * the full fiber (fixed K) at each scaled level tau = b^-2 log(K_*/K) in TAUS above the peak,
    plus the level where the depth eps_n = exp(-(n+1) pi gamma/omega) equals 1e-2 (rounded to 0.01), by pseudo-arclength continuation of the 7 equations (6 gluing + level) in the
    8 unknowns of exp2_core.Glue.  The fiber is followed until it closes;
  * on every fiber point the scaled observables of BOUNDED_DEFICIT.md: scaled axis slopes
    sigma = Q'(axis)/b, the axis values mu = U(+-1) = b^-1 log(G^2 P/(m^3 alpha)), the phase
    length T = int dx/sqrt(B) (B = Q/b), and the fast-mode amplitude h = <eta v> of
    BOUNDED_DEFICIT.md section 1 by quadrature in the phase coordinate.
Double precision throughout (Taylor integrator with exact Jacobians, see exp2_core.py).

Run from this folder:
    python3 -B exp2_upper.py [--jobs 7] [--scratch DIR]
Bulk output (one .npz per order) goes to DIR (default ./exp2_scratch); the summary tables are
made by exp2_analysis.py.  Takes a few minutes on 7 processes.
"""
import argparse
import os
import pathlib
import sys
import time

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

TAUS = [3.74, 3.76, 3.8, 3.9, 4.0, 4.25, 4.5, 5.0, 5.5, 6.0, 7.0, 8.0, 10.0, 12.5, 15.0, 17.5, 20.0, 25.0, 30.0,
        35.0, 40.0, 50.0, 60.0]
NS = 1201          # samples per half for the quadratures (t = s^2, s uniform)


def C():
    import exp2_core
    return exp2_core


# ----------------------------------------------------------------------------- linear algebra helpers
def nullvec(A):
    _, _, vt = np.linalg.svd(A)
    return vt[-1]


def solve_newton(fun, Z, S, rs, tol=1e-12, maxit=12, extra=None):
    """Newton for square systems fun(Z) -> (r, D) in scaled unknowns Z/S.  extra: (row, value)."""
    for it in range(maxit):
        out = fun(Z)
        if out is None:
            return None, it
        r, D = out
        if extra is not None:
            row, rhs = extra
            r = np.append(r, row @ (Z / S) - rhs)
            D = np.vstack([D, row / S])
        Ds = D * S[None, :]
        try:
            dz = np.linalg.solve(Ds, -r)
        except np.linalg.LinAlgError:
            return None, it
        Z = Z + dz * S
        if np.max(np.abs(dz)) < 1e-11 * max(1.0, np.max(np.abs(Z / S))) and np.max(np.abs(r[:len(rs)]) / rs) < 1e3 * tol:
            out = fun(Z)
            if out is None:
                return None, it
            r2 = out[0]
            if np.max(np.abs(r2) / rs) < tol * 1e2:
                return Z, it + 1
    return None, maxit


def pa_step(fun, Z, t, ds, S, rs, maxit=8):
    """One pseudo-arclength predictor-corrector step.  Returns (Z_new, tangent, iterations) or None."""
    Zp = Z + ds * t * S
    Zc = Zp.copy()
    for it in range(maxit):
        out = fun(Zc)
        if out is None:
            return None
        r, D = out
        Ds = D * S[None, :]
        A = np.vstack([Ds, t])
        rhs = -np.append(r, t @ ((Zc - Zp) / S))
        try:
            dz = np.linalg.solve(A, rhs)
        except np.linalg.LinAlgError:
            return None
        Zc = Zc + dz * S
        if np.max(np.abs(dz)) < 1e-11 * max(1.0, np.max(np.abs(Zc / S))):
            out = fun(Zc)
            if out is None:
                return None
            r, D = out
            if np.max(np.abs(r) / rs) < 1e-10:
                tn = nullvec(D * S[None, :])
                if tn @ t < 0:
                    tn = -tn
                return Zc, tn, it + 1
    return None


def continue_curve(fun, Z0, t0, S, rs, ds0, ds_max, stop, max_steps=4000, max_angle=0.12, ds_min=1e-9):
    """Generic pseudo-arclength continuation; stop(Z, t, history) -> True ends the run."""
    Z, t, ds = Z0.copy(), t0 / np.linalg.norm(t0), ds0
    hist = [(Z.copy(), t.copy())]
    for _ in range(max_steps):
        res = pa_step(fun, Z, t, ds, S, rs)
        if res is None or np.arccos(np.clip(res[1] @ t, -1, 1)) > max_angle:
            ds *= 0.5
            if ds < ds_min:
                raise RuntimeError('continuation stalled')
            continue
        Z, t, its = res
        hist.append((Z.copy(), t.copy()))
        if stop(Z, t, hist):
            break
        ds = min(ds * (1.6 if its <= 3 else 1.0), ds_max)
    return hist


# ----------------------------------------------------------------------------- the problem pieces
class Order:
    def __init__(self, n):
        self.core = C()
        self.n = n
        self.gl = self.core.Glue(n)
        self.od = self.core.order_data(n)
        self.S = self.core.xscale(self.od)
        self.rs6 = self.gl.scales(None)

    # full gluing system in X (8 unknowns), 6 equations
    def glue(self, X):
        r, ok, D = self.gl.residual(X)
        if not ok or not np.all(np.isfinite(r)) or X[2] <= 0 or X[6] <= 0:
            return None
        return r, D

    def fiber_sys(self, K):
        core = self.core

        def f(X):
            out = self.glue(X)
            if out is None:
                return None
            r, D = out
            zl = X[:4]
            r = np.append(r, (core.kval(zl) - K) / K)
            row = np.zeros(8)
            row[:4] = core.kgrad(zl) / K
            return r, np.vstack([D, row])
        return f

    # Kerr resonance curve: e_L = 0, unknowns (gL,uL,aL,gR,uR,aR,c)
    def kerr_sys(self):
        def f(Z):
            X = np.insert(Z, 3, 0.0)
            out = self.glue(X)
            if out is None:
                return None
            r, D = out
            return r, np.delete(D, 3, axis=1)
        return f

    # symmetric branch: unknowns z = (g,u,a,e), equations Q'(1) = G'(1) = w(1) = 0
    def sym_sys(self):
        core = self.core

        def f(z):
            st, E, Jm, nd, _ = core.side(z, self.gl.H, self.gl.N)
            if st != 0:
                return None
            idx = [1, 3, 5]
            return E[idx], Jm[idx, :]
        return f


def kerr_X(o, G0, G1):
    """Explicit Kerr (affine) profile G = G0 + G1 x, Q = (1 - x^2)(1 - 3 G0 - G1 x) on [-1, 1], with its
    divided mode glued if possible.  Returns (X, mode mismatch)."""
    core = o.core
    zl = [G0 - G1, G1, 2 * (1 - 3 * G0 + G1), 0.0]
    zr = [G0 + G1, -G1, 2 * (1 - 3 * G0 - G1), 0.0]
    sl, EL, _, _, _ = core.side(zl, o.gl.H, o.gl.N)
    sr, ER, _, _, _ = core.side(zr, o.gl.H, o.gl.N)
    if sl or sr:
        return None, np.nan
    YL, wL, YR, wR = EL[4], EL[5], ER[4], ER[5]
    mis = (YL * wR + wL * YR) / (abs(YL * wR) + abs(wL * YR))
    c = -wL / wR if abs(wR) > abs(YR) else YL / YR
    return np.array(zl[:3] + [0.0] + zr[:3] + [c]), mis


def kerr_vertices(o, Klevels):
    """Kerr resonance curve of order n, parametrized by the tilt G1 >= 0 from the seed (G0 = m_n,
    G1 = 0): for each G1 the mode condition fixes G0.  Returns {K: X} at the requested levels and
    the sampled K along the curve."""
    from scipy.optimize import brentq
    core = o.core
    m, b = o.od['m'], o.od['b']
    Kmin = min(Klevels) * (1 - 1e-6) if Klevels else o.od['Kn'] * (1 - 1e-4)

    def G0_of(G1, guess, width):
        f = lambda G0: kerr_X(o, G0, G1)[1]
        lo, hi = guess - width, guess + width
        for _ in range(40):
            if f(lo) * f(hi) < 0:
                break
            lo, hi = guess - 2 * (guess - lo), guess + 2 * (hi - guess)
        return brentq(f, lo, hi, xtol=1e-16, rtol=1e-15)
    curve = [(0.0, m, o.od['Kn'])]
    G1, dG, G0 = 0.0, 0.02 * b, m
    while curve[-1][2] > Kmin and G1 < 0.2:
        G1n = G1 + dG
        guess = G0 if len(curve) < 2 else curve[-1][1] + (curve[-1][1] - curve[-2][1]) * dG / max(G1 - curve[-2][0], 1e-300)
        try:
            G0n = G0_of(G1n, guess, 1e-3 * b)
        except ValueError:
            dG /= 2
            continue
        X, _ = kerr_X(o, G0n, G1n)
        if X is None or o.gl.order(X) != o.n:
            dG /= 2
            if dG < 1e-9:
                break
            continue
        G1, G0 = G1n, G0n
        curve.append((G1, G0, core.kval(X[:4])))
        dG = min(dG * 1.3, 0.05 * b)
    arr = np.array(curve)
    out = {}
    for K in Klevels:
        idx = np.where((arr[:-1, 2] - K) * (arr[1:, 2] - K) <= 0)[0]
        if len(idx) == 0:
            continue
        i = idx[0]

        def kres(G1):
            G0 = G0_of(G1, np.interp(G1, arr[:, 0], arr[:, 1]), 1e-4 * b)
            X, _ = kerr_X(o, G0, G1)
            return core.kval(X[:4]) - K
        G1k = brentq(kres, arr[i, 0], arr[i + 1, 0], xtol=1e-16, rtol=1e-15)
        G0k = G0_of(G1k, np.interp(G1k, arr[:, 0], arr[:, 1]), 1e-4 * b)
        X, _ = kerr_X(o, G0k, G1k)
        # polish on the full system with e_L = 0 held fixed
        out[K] = X
    return out, arr[:, 2]


def symmetric_branch(o, Klevels):
    """Odd n: follow the symmetric branch from the seed into e < 0, locate the maximum of K."""
    core = o.core
    f = o.sym_sys()
    S4 = o.S[:4]
    rs3 = np.array([o.od['b'], o.od['b'], 1.0])
    z0 = core.seed(o.n)[:4]
    r, D = f(z0)
    t0 = nullvec(D * S4[None, :])
    if t0[3] > 0:
        t0 = -t0
    Kn = o.od['Kn']
    hist = continue_curve(f, z0, t0, S4, rs3, 1e-4, 0.01,
                          stop=lambda Z, t, h: len(h) > 5 and core.kval(Z) < Kn * (1 - 1e-7), max_steps=20000)
    Ks = np.array([core.kval(Z) for Z, _ in hist])
    i = int(np.argmax(Ks))

    # refine: maximize K(e) with (g,u,a) solved at fixed e
    def solve_at(e, zg):
        def g3(z3):
            out = f(np.r_[z3, e])
            if out is None:
                return None
            return out[0], out[1][:, :3]
        z3, _ = solve_newton(g3, zg[:3].copy(), S4[:3], rs3)
        return None if z3 is None else np.r_[z3, e]

    from scipy.optimize import minimize_scalar
    zc = hist[i][0]
    ea, eb = hist[max(i - 1, 0)][0][3], hist[min(i + 1, len(hist) - 1)][0][3]
    lo, hi = min(ea, eb), max(ea, eb)
    cache = {}

    def negK(e):
        z = solve_at(e, zc)
        cache[e] = z
        return -core.kval(z) if z is not None else 0.0
    res = minimize_scalar(negK, bounds=(lo, hi), method='bounded', options=dict(xatol=1e-13 * abs(zc[3])))
    zpk = solve_at(res.x, zc)
    peak = core.kval(zpk)
    # symmetric points at levels above K_n (on the rising part, before the maximum)
    pts = {}
    for K in Klevels:
        if K <= Kn or K >= peak:
            continue
        j = np.where((Ks[:i] - K) * (Ks[1:i + 1] - K) <= 0)[0]
        if len(j) == 0:
            continue
        j = j[0]
        zg = hist[j][0] + (K - Ks[j]) / (Ks[j + 1] - Ks[j]) * (hist[j + 1][0] - hist[j][0])

        def g4(z, K=K):
            out = f(z)
            if out is None:
                return None
            r, D = out
            return np.append(r, (core.kval(z) - K) / K), np.vstack([D, core.kgrad(z) / K])
        zs, _ = solve_newton(g4, zg, S4, np.r_[rs3, 1.0])
        if zs is not None:
            pts[K] = np.r_[zs, zs[:3], 1.0]
    return peak, zpk, pts


def trace_fiber(o, K, X0):
    """Follow the fixed-K fiber through X0 until it closes.  The continuation runs in the variables
    (gL, uL, aL, eL, gR, uR, aR, lam) with c = sc exp(lam): c = eR/eL keeps its sign on a fiber
    (it is finite and nonzero at the Kerr vertices and cannot vanish elsewhere) but ranges over
    several decades at large tau."""
    sc = np.sign(X0[7])
    f8 = o.fiber_sys(K)

    def f(Z):
        X = Z.copy()
        X[7] = sc * np.exp(Z[7])
        out = f8(X)
        if out is None:
            return None
        r, D = out
        D = D.copy()
        D[:, 7] *= X[7]
        return r, D
    Z0 = X0.copy()
    Z0[7] = np.log(abs(X0[7]))
    rs = np.r_[o.rs6, 1.0]
    r, D = f(Z0)
    t0 = nullvec(D * o.S[None, :])
    if t0[3] < 0:
        t0 = -t0
    start = Z0 / o.S
    run = [0.0]

    def stop(Z, t, h):
        last = np.linalg.norm((h[-1][0] - h[-2][0]) / o.S)
        run[0] += last
        if len(h) < 12:
            return False
        d = np.linalg.norm(Z / o.S - start)
        return run[0] > 4 * last and d < 1.2 * last
    hist = continue_curve(f, Z0, t0, o.S, rs, 1e-3 * o.size, 0.06 * o.size, stop, max_steps=12000, max_angle=0.12)
    pts = np.array([Z for Z, _ in hist])
    closed = np.linalg.norm(pts[-1] / o.S - start) <= 1.2 * np.linalg.norm((pts[-1] - pts[-2]) / o.S)
    pts[:, 7] = sc * np.exp(pts[:, 7])
    return pts, bool(closed)


# ----------------------------------------------------------------------------- observables
def observables(o, X):
    """Scaled quantities of BOUNDED_DEFICIT.md for one glued profile X."""
    core = o.core
    from scipy.integrate import cumulative_simpson, simpson
    from scipy.special import eval_legendre
    b, m, l, alpha = o.od['b'], o.od['m'], o.od['l'], o.od['alpha']
    s = np.linspace(0, 1, NS)
    t = s * s
    gL, uL, aL, eL, gR, uR, aR, c = X
    halves = []
    for z in ([gL, uL, aL, eL], [gR, uR, aR, c * eL]):
        st, E, Jm, nd, xo = core.side(z, o.gl.H, o.gl.N, tout=t)
        halves.append(xo)
    phis, Bs, Fs = [], [], []
    for xo, a in zip(halves, [aL, aR]):
        B = xo[:, 0] / b
        integ = np.empty_like(s)
        integ[1:] = 2 * s[1:] / np.sqrt(B[1:])
        integ[0] = 2 / np.sqrt(a / b)
        phis.append(cumulative_simpson(integ, x=s, initial=0.0))
        Bs.append(B)
        Fs.append(np.log(xo[:, 2] / m) / b)
    T = phis[0][-1] + phis[1][-1]
    hsum = 0.0
    for k, (phi, B, F, a) in enumerate(zip(phis, Bs, Fs, [aL, aR])):
        theta = np.pi * phi / T if k == 0 else np.pi * (T - phi) / T
        y = -np.cos(theta)
        eta = np.sqrt(2 * l + 1) * eval_legendre(l, y)
        invj = np.empty_like(s)
        invj[1:] = np.sin(theta[1:]) * (np.pi / T) / np.sqrt(B[1:])
        invj[0] = 2 * np.pi**2 / (T * T * (a / b))
        integ = 0.5 * eta * F * np.sqrt(invj) * 2 * s
        hsum += simpson(integ, x=s)
    PL = aL * uL + 2 * gL * (1 - gL)
    PR = aR * uR + 2 * gR * (1 - gR)
    muL = np.log(gL**2 * PL / (m**3 * alpha)) / b
    muR = np.log(gR**2 * PR / (m**3 * alpha)) / b
    K = core.kval(X[:4])
    return dict(K=K, tau=float(np.log(core.KSTAR / K) / b**2), sigL=aL / b, sigR=aR / b,
                rho=float(np.log(aR / aL)), muL=muL, muR=muR, T=T, aphase=(np.pi / T)**2 - 1, h=hsum,
                eL=eL, sign=int(np.sign(eL)), order=o.gl.order(X),
                KR=core.kval([gR, uR, aR, c * eL]))


OBS_KEYS = ['K', 'tau', 'sigL', 'sigR', 'rho', 'muL', 'muR', 'T', 'aphase', 'h', 'eL', 'sign', 'order', 'KR']


# ----------------------------------------------------------------------------- driver per order
def run_order(n, scratch):
    os.environ['EXP2_SCRATCH'] = str(scratch)
    t_start = time.time()
    o = Order(n)
    core = o.core
    Kn = o.od['Kn']
    from scipy.optimize import brentq
    tau_eps = round(brentq(lambda t: np.log(core.depth(n, core.K_of_tau(n, t))) - np.log(1e-2), 3.0, 400), 2)
    levels = {tau: core.K_of_tau(n, tau) for tau in sorted(set(TAUS) | {tau_eps})}
    log = [f'order {n}: b={o.od["b"]:.6g} K_n={Kn!r}']
    below = [K for K in levels.values() if K < Kn]
    verts, Kcurve = kerr_vertices(o, below)
    log.append(f'  Kerr curve: {len(Kcurve)} points, vertices at {len(verts)} levels')
    peak, zpk, sym = (Kn, None, {})
    if n % 2 == 1:
        peak, zpk, sym = symmetric_branch(o, list(levels.values()))
        log.append(f'  symmetric peak C_n = {peak!r}  (e = {zpk[3]:.6g}), symmetric starts {len(sym)}')
    fibers = {}
    for tau, K in levels.items():
        if K >= peak:
            continue
        if K in verts:
            X0 = verts[K]
            # mirror vertex: reflection of the Kerr profile, used for the size estimate
            Xm = np.r_[X0[4:7], 0.0, X0[0:3], 1.0 / X0[7]]
            dd = (X0 - Xm) / o.S
            dd[7] = np.log(abs(X0[7])) - np.log(abs(Xm[7]))
            o.size = max(np.linalg.norm(dd), 1e-3)
        elif K in sym:
            X0 = sym[K]
            o.size = 0.05
        else:
            log.append(f'  tau={tau}: no start point')
            continue
        try:
            pts, closed_flag = trace_fiber(o, K, X0)
        except RuntimeError as err:
            log.append(f'  tau={tau}: {err}')
            continue
        obs = np.array([[observables(o, X)[k] for k in OBS_KEYS] for X in pts])
        closed = np.linalg.norm((pts[-1] - pts[0]) / o.S)
        nk = int(np.sum(np.abs(np.diff(np.sign(pts[:, 3]))) > 0))
        orders = sorted(set(obs[:, OBS_KEYS.index('order')].astype(int)))
        log.append(f'  tau={tau:6.2f} K={K:.15f} points={len(pts):4d} closed={closed_flag} closure={closed:.2e} '
                   f'eL sign changes={nk} orders={orders} '
                   f'max|K_R/K_L-1|={np.max(np.abs(obs[:, -1] / obs[:, 0] - 1)):.1e}')
        if closed_flag:
            fibers[tau] = dict(X=pts, obs=obs)
    out = pathlib.Path(scratch) / f'exp2_fibers_n{n:02d}.npz'
    np.savez_compressed(out, n=n, peak=peak, zpk=zpk if zpk is not None else np.zeros(4),
                        Kcurve=Kcurve, taus=np.array(sorted(fibers)),
                        **{f'X_{tau}': fibers[tau]['X'] for tau in fibers},
                        **{f'obs_{tau}': fibers[tau]['obs'] for tau in fibers}, keys=np.array(OBS_KEYS))
    log.append(f'  done in {time.time() - t_start:.1f} s')
    return '\n'.join(log)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--jobs', type=int, default=7)
    ap.add_argument('--scratch', default=os.environ.get('EXP2_SCRATCH', 'exp2_scratch'))
    ap.add_argument('--orders', default='4-12')
    args = ap.parse_args()
    a, b = args.orders.split('-') if '-' in args.orders else (args.orders, args.orders)
    orders = list(range(int(a), int(b) + 1))
    scratch = pathlib.Path(args.scratch).resolve()
    scratch.mkdir(parents=True, exist_ok=True)
    os.environ['EXP2_SCRATCH'] = str(scratch)
    C().lib()            # compile once before forking workers
    from multiprocessing import get_context
    with get_context('spawn').Pool(min(args.jobs, 7)) as pool:
        for txt in pool.starmap(run_order, [(n, scratch) for n in orders]):
            print(txt, flush=True)


if __name__ == '__main__':
    main()
