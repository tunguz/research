"""FLOATING POINT: how far the finite-order solutions are from the scaled limit, measured in the
variables of the BOUNDED_DEFICIT.md system (12), not only in the projected plane (rho, h).

Input: the fiber files exp2_fibers_nXX.npz written by exp2_upper.py of the depth experiments
(review/depth-experiments-2026-12-17), one per order, 24 levels each, both signs.  Each fiber point
X = (gL, uL, aL, eL, gR, uR, aR, c) is an exact (double precision) order-n solution.

For a fiber point at scaled level tau:
  * the finite profile is re-integrated from both axes (exp2_core.side) on a fine grid; with
    B = Q/b, the phase  theta = (pi/T) int dx/sqrt(B),  T = int dx/sqrt(B)  (PHASE_COORDINATES.md
    section 1), the phase Jacobian j = dx/dy = sqrt(B) T/(pi sin theta), p = log j, the log
    variable U = b^-1 log(G^2 P/(m^3 alpha)) with P = Q G'' + Q'G' - Q G'^2/G + 2G(1-G), the axis
    values mu_-+ = U(-+1), the phase defect xi = l((pi/T)^2 - 1) (BOUNDED_DEFICIT.md (3)), and the
    fast amplitude h (taken from the Experiment 2 observables);
  * the matched limit point is the point of the limiting circle at the same tau nearest in the
    normalized plane (rho/rho_K, |h|/h_0); its profile is  j = z(r)/sin theta,
    r = omega theta - s_-,  U = (5/2)(omega^2 q(r) + 1)  (BOUNDED_DEFICIT.md section 3), reflected
    theta -> pi - theta when rho > 0;
  * the distances  dp = sup|p_n - p_inf|,  dU = sup|U_n - U_inf|,  dmu = max|mu_n - mu_inf|,
    dh = ||h_n| - h_inf|,  |T_n - pi|,  |xi_n|,  and the normalized plane distance dist2.

Output: limit_fp_distances.csv (small) here; the per-point table goes to SCRATCH.
Run:  EXP2_DIR=<copy of the depth-experiments folder> python -B limit_fp.py SCRATCH FIBERDIR [FIBERDIR ...]
"""
import csv
import math
import os
import pathlib
import sys

import numpy as np
from scipy.integrate import solve_ivp, cumulative_simpson
from scipy.optimize import brentq

HERE = pathlib.Path(__file__).resolve().parent
EXP2 = pathlib.Path(os.environ.get('EXP2_DIR', HERE.parent.parent / 'depth-experiments-2026-12-17'))
sys.path.insert(0, str(EXP2))
sys.path.insert(0, str(HERE))
TAU0 = 15 / 4
NS = 1601


# ----------------------------------------------------------------------------- the limit (floating)
class LimitLevel:
    """Limiting circle at level tau: quarter-circle table in phi in [0, pi/2] and profiles."""

    def __init__(self, tau, nphi=121):
        from limit_cert import fp_R0, fp_level_d0
        self.tau = tau
        self.omega = (4 * tau / 15) ** 0.25
        goal = math.pi * self.omega
        self.goal = goal
        self.dmin = brentq(lambda d: self._H(d, 0.0)[0] - goal, -0.999999, 0.99, xtol=1e-14)
        self.dmax = brentq(lambda d: fp_R0(d) - goal, -0.999999, 0.99, xtol=1e-14)
        # phi = (pi/2)(1 - u^2), u uniform: h ~ u near the vertex, so the table is linear there
        self.us = np.linspace(1, 0, nphi)
        self.phis = (math.pi / 2) * (1 - self.us ** 2)
        self.rows = [self.point(ph) for ph in self.phis]
        self.rho = np.array([r['rho'] for r in self.rows])
        self.h = np.array([r['h'] for r in self.rows])
        self.rhoK = abs(self.rho[-1])
        self.h0 = self.h[0]

    @staticmethod
    def _sol(d0):
        from limit_cert import fp_R0
        R0 = fp_R0(d0)

        def rhs(r, v):
            q, p, Y, Yp, IY = v
            return [p, 0.5 * (q * q - 1), Yp, q * Y, Y]
        return solve_ivp(rhs, (0, R0 + 0.2), [d0, 0, 1, 0, 0], method='DOP853', rtol=1e-12, atol=1e-14,
                         dense_output=True), R0

    def _H(self, d0, phi):
        from limit_cert import fp_first_zero
        sol, R0 = self._sol(d0)
        c, s = math.cos(phi), math.sin(phi)
        sp = 0.0 if c < 1e-15 else fp_first_zero(lambda r: c * sol.sol(r)[2] + s * sol.sol(r)[1], R0 + 0.1)
        sm = fp_first_zero(lambda r: c * sol.sol(r)[2] - s * sol.sol(r)[1], R0 + 0.1)
        return sp + sm, sp, sm, sol

    def point(self, phi):
        if phi <= 0:
            d0 = self.dmin
        elif phi >= math.pi / 2:
            d0 = self.dmax
        else:
            lo, hi = self.dmin - 1e-9, self.dmax + 1e-9
            d0 = brentq(lambda d: self._H(d, phi)[0] - self.goal, lo, hi, xtol=1e-14)
        H, sp, sm, sol = self._H(d0, phi)
        c, s = math.cos(phi), math.sin(phi)
        z = lambda r: (c * sol.sol(abs(r))[2] + np.sign(r) * s * sol.sol(abs(r))[1])
        dz = lambda r: (c * sol.sol(abs(r))[3] + s * 0.5 * (sol.sol(abs(r))[0] ** 2 - 1))
        area = (c * sol.sol(sp)[4] + s * (sol.sol(sp)[0] - d0)) + (c * sol.sol(sm)[4] - s * (sol.sol(sm)[0] - d0))
        Z0 = 2 * self.omega / area
        zpR = c * sol.sol(sp)[3] + s * 0.5 * (sol.sol(sp)[0] ** 2 - 1)
        zpL = c * sol.sol(sm)[3] - s * 0.5 * (sol.sol(sm)[0] ** 2 - 1)
        sigR = -2 * self.omega * Z0 * zpR
        sigL = -2 * self.omega * Z0 * zpL
        kappa = self.omega ** 4 * Z0 * c * (1 - d0 * d0)
        return dict(phi=phi, d0=d0, sp=sp, sm=sm, sol=sol, Z0=Z0, c=c, s=s, rho=math.log(sigR / sigL),
                    h=math.sqrt(max(math.pi * kappa / 16, 0.0)), sigL=sigL, sigR=sigR,
                    muL=2.5 * (self.omega ** 2 * sol.sol(sm)[0] + 1), muR=2.5 * (self.omega ** 2 * sol.sol(sp)[0] + 1))

    def nearest(self, rho, h):
        """Nearest limit point in the normalized plane (projection on the tabulated polyline,
        then one exact limit point at the interpolated phi); returns (row, mirrored, dist)."""
        mir = rho > 0
        P = np.array([-abs(rho) / self.rhoK, abs(h) / self.h0])
        V = np.column_stack([self.rho / self.rhoK, self.h / self.h0])
        best = (np.inf, 0.0)
        for k in range(len(V) - 1):
            a, e = V[k], V[k + 1] - V[k]
            u = min(max(np.dot(P - a, e) / max(np.dot(e, e), 1e-300), 0.0), 1.0)
            dd = np.linalg.norm(a + u * e - P)
            if dd < best[0]:
                best = (dd, self.us[k] + u * (self.us[k + 1] - self.us[k]))
        row = self.point((math.pi / 2) * (1 - best[1] ** 2))
        dist = math.hypot(row['rho'] / self.rhoK - P[0], row['h'] / self.h0 - P[1])
        return row, mir, dist

    def profile(self, row, theta, mirror):
        """p_inf and U_inf at phase angles theta (array in (0, pi))."""
        th = np.pi - theta if mirror else theta
        r = self.omega * th - row['sm']
        sol, c, s = row['sol'], row['c'], row['s']
        v = sol.sol(np.abs(r))
        z = row['Z0'] * (c * v[2] + np.sign(r) * s * v[1])
        p = np.log(z / np.sin(th))
        U = 2.5 * (self.omega ** 2 * v[0] + 1)
        return p, U


# ----------------------------------------------------------------------------- finite profiles
def finite_profile(core, od, X, H, N):
    """theta, p, U on both halves (axis points excluded), T, mu_L, mu_R."""
    b, m, l, alpha = od['b'], od['m'], od['l'], od['alpha']
    s = np.linspace(0, 1, NS)
    t = s * s
    gL, uL, aL, eL, gR, uR, aR, c = X
    halves = []
    for z, e in (([gL, uL, aL, eL], eL), ([gR, uR, aR, c * eL], c * eL)):
        st, E, Jm, nd, xo = core.side(z, H, N, tout=t)
        halves.append((xo, e, z[2]))
    phis = []
    for xo, e, a in halves:
        B = xo[:, 0] / b
        integ = np.empty_like(s)
        integ[1:] = 2 * s[1:] / np.sqrt(B[1:])
        integ[0] = 2 / np.sqrt(a / b)
        phis.append(cumulative_simpson(integ, x=s, initial=0.0))
    T = phis[0][-1] + phis[1][-1]
    th_all, p_all, U_all, F_all = [], [], [], []
    for k, ((xo, e, a), phi) in enumerate(zip(halves, phis)):
        Q, Qp, G, Gp, Yd = xo[:, 0], xo[:, 1], xo[:, 2], xo[:, 3], xo[:, 4]
        Gpp = e * Yd
        P = Q * Gpp + Qp * Gp - Q * Gp ** 2 / G + 2 * G * (1 - G)
        U = np.log(G * G * P / (m ** 3 * alpha)) / b
        theta = np.pi * phi / T if k == 0 else np.pi * (T - phi) / T
        B = Q / b
        sl = slice(1, None)
        p = np.log(np.sqrt(B[sl]) * T / (np.pi * np.sin(theta[sl])))
        th_all.append(theta[sl])
        p_all.append(p)
        U_all.append(U[sl])
        F_all.append(np.log(G[sl] / m) / b)
    PL = aL * uL + 2 * gL * (1 - gL)
    PR = aR * uR + 2 * gR * (1 - gR)
    muL = np.log(gL ** 2 * PL / (m ** 3 * alpha)) / b
    muR = np.log(gR ** 2 * PR / (m ** 3 * alpha)) / b
    halves_out = []
    for th, p, U, F in zip(th_all, p_all, U_all, F_all):
        o = np.argsort(th)
        halves_out.append((th[o], p[o], U[o], F[o]))
    return halves_out, T, muL, muR


def zl_norms(pieces, l):
    """The three parts of the Z_l norm of BOUNDED_DEFICIT.md section 1 for a function given on the
    two halves as (theta, W) pieces (y = -cos theta, measure dy/2):  ||W||_2,  l^-1 ||sqrt(A) W'||_2,
    l^-1/2 ||W||_inf.  Note sqrt(A) dW/dy = dW/dtheta.  Derivatives are taken on each half."""
    from scipy.integrate import trapezoid
    I2 = D2 = 0.0
    sup = 0.0
    for theta, W in pieces:
        wt = np.sin(theta) / 2
        I2 += trapezoid(W * W * wt, theta)
        dW = np.gradient(W, theta)
        D2 += trapezoid(dW * dW * wt, theta)
        sup = max(sup, float(np.max(np.abs(W))))
    return math.sqrt(I2), math.sqrt(D2) / l, sup / math.sqrt(l)


def main():
    scratch = pathlib.Path(sys.argv[1])
    dirs = [pathlib.Path(d) for d in sys.argv[2:]]
    os.environ.setdefault('EXP2_SCRATCH', str(scratch / 'exp2lib'))
    import exp2_core as core
    files = {}
    for d in dirs:
        for f in sorted(d.glob('exp2_fibers_n*.npz')):
            files[int(f.stem[-2:])] = f
    orders = sorted(files)
    taus_want = [float(x) for x in os.environ.get('LIMIT_FP_TAUS', '4.5,6,10,20,30').split(',')]
    npts = int(os.environ.get('LIMIT_FP_POINTS', '16'))
    levels = {}
    rows = []
    for n in orders:
        d = np.load(files[n])
        keys = list(d['keys'])
        od = core.order_data(n)
        gl = core.Glue(n)
        taus = [float(t) for t in d['taus']]
        from scipy.optimize import brentq as _bq
        tau_eps = _bq(lambda t: np.log(core.depth(n, core.K_of_tau(n, t))) - np.log(1e-2), 3.0, 400)
        for tau in taus:
            if not any(abs(tau - tw) < 1e-9 for tw in taus_want) or tau > tau_eps + 0.01:
                continue
            if tau not in levels:
                levels[tau] = LimitLevel(tau)
            LL = levels[tau]
            X, obs = d[f'X_{tau}'], d[f'obs_{tau}']
            idx = np.unique(np.linspace(0, len(X) - 1, npts).astype(int))
            for i in idx:
                o = {k: obs[i, keys.index(k)] for k in keys}
                row, mir, dist = LL.nearest(o['rho'], o['h'])
                halves, T, muL, muR = finite_profile(core, od, X[i], gl.H, gl.N)
                from scipy.special import eval_legendre
                lq = od['l']
                dp = dU = 0.0
                dpieces, lpieces = [], []
                for th, p, U, F in halves:
                    pinf, Uinf = LL.profile(row, th, mir)
                    ok = (th > 1e-3) & (th < np.pi - 1e-3)
                    dp = max(dp, float(np.max(np.abs(p - pinf)[ok])))
                    dU = max(dU, float(np.max(np.abs(U - Uinf)[ok])))
                    # W = sqrt(j) F - h eta for the finite profile; W_inf = (2/5) sqrt(j_inf) U_inf
                    eta = math.sqrt(2 * lq + 1) * eval_legendre(lq, -np.cos(th))
                    Wn = np.exp(p / 2) * F - o['h'] * eta
                    Winf = 0.4 * np.exp(pinf / 2) * Uinf
                    dpieces.append((th, Wn - Winf))
                    lpieces.append((th, Winf))
                zW = zl_norms(dpieces, lq)
                zW0 = zl_norms(lpieces, lq)
                mL, mR = (row['muR'], row['muL']) if mir else (row['muL'], row['muR'])
                # C^1 comparison: angle between the finite fiber and the limit circle at the matched
                # point, in the normalized plane (rho/rho_K, h/h_0)
                jm, jp = (i - 1) % len(X), (i + 1) % len(X)
                rr, hh = obs[:, keys.index('rho')], obs[:, keys.index('h')]
                # signed tangent, mapped to the arc h >= 0 by the sign of h at the point (so that the
                # tangent is not folded at a Kerr vertex, where h changes sign)
                sg = 1.0 if o['h'] >= 0 else -1.0
                tf = np.array([(rr[jp] - rr[jm]) / LL.rhoK, sg * (hh[jp] - hh[jm]) / LL.h0])
                if mir:
                    tf[0] = -tf[0]
                dph = 1e-4
                pa = LL.point(max(row['phi'] - dph, 0.0))
                pb = LL.point(min(row['phi'] + dph, math.pi / 2))
                tl = np.array([(pb['rho'] - pa['rho']) / LL.rhoK, (pb['h'] - pa['h']) / LL.h0])
                cosang = abs(np.dot(tf, tl)) / (np.linalg.norm(tf) * np.linalg.norm(tl))
                ang = math.degrees(math.acos(min(cosang, 1.0)))
                rows.append(dict(n=n, tau=tau, b=od['b'], l=od['l'], point=int(i), rho=o['rho'], h=o['h'], angle=ang,
                                 dist2=dist, dp=dp, dU=dU, dmu=max(abs(muL - mL), abs(muR - mR)),
                                 dh=abs(abs(o['h']) - row['h']), dT=abs(T - math.pi),
                                 dW2=zW[0], dWd=zW[1], dWinf=zW[2], dWZ=sum(zW), WZ_lim=sum(zW0),
                                 xi=od['l'] * ((math.pi / T) ** 2 - 1), h_lim=row['h'], phi_lim=row['phi']))
            print(f'n={n} tau={tau}: {len(idx)} points, max dp={max(r["dp"] for r in rows if r["n"] == n and r["tau"] == tau):.3g}'
                  f' max dU={max(r["dU"] for r in rows if r["n"] == n and r["tau"] == tau):.3g}', flush=True)
    with open(scratch / 'limit_fp_points.csv', 'w', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    # per (n, tau) maxima
    out = []
    for n in orders:
        for tau in sorted({r['tau'] for r in rows}):
            sel = [r for r in rows if r['n'] == n and r['tau'] == tau]
            if not sel:
                continue
            out.append(dict(n=n, tau=tau, b=sel[0]['b'], **{k: max(abs(r[k]) for r in sel)
                                                            for k in ['dist2', 'angle', 'dp', 'dU', 'dmu', 'dh', 'dT', 'xi', 'dW2', 'dWd', 'dWinf', 'dWZ', 'WZ_lim']}))
    target = pathlib.Path(os.environ.get('LIMIT_FP_OUT', HERE / 'limit_fp_distances.csv'))
    with open(target, 'w', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=list(out[0]))
        w.writeheader()
        for r in out:
            w.writerow({k: (f'{v:.5g}' if isinstance(v, float) else v) for k, v in r.items()})
    print('wrote', target)


if __name__ == '__main__':
    main()
