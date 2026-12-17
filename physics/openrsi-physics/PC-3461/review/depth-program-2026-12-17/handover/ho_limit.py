"""The corner K -> K_*: limiting order sets in the scaled axis plane (mu, nu), and the limiting collar.

Floating point (scipy). Uses exp2_limit.py (copied from review/depth-experiments-2026-12-17) for the
limiting circle of BOUNDED_DEFICIT.md eqs. (19)-(25) at scaled level tau (omega_hat = (4 tau/15)^(1/4),
limiting depth eps_inf = exp(-pi omega_hat)).

Map to the scaled axis variables of NEAR_EXTREMAL_LIMIT.md section 1 (my derivation, leading order in b):
  mu = (U_axis - U0(m))/gamma^2 with U_axis = log(m_n^3 alpha_n) + b U_BD(axis), gamma^2 = omega_hat^2 b and
       log(m_n^3 alpha_n / (m^3 alpha)) = -(5/2) b (1 + omega_hat^2) + O(b^2):
       mu = (U_BD(axis) - 2.5 (1 + omega_hat^2))/omega_hat^2  =  2.5 (q_axis - 1)   (U_BD = 2.5 (omega_hat^2 q + 1));
  nu = (F_axis - F0(m))/gamma^(3/2), F_axis = log m_n + b F_BD(axis), F_BD(axis) ~ h sqrt(2l+1) (+-1)^l / sqrt(j_axis),
       j_axis = sigma_axis/2 (phase Jacobian at the end, sigma = |B_x| there):
       |nu| = sqrt(2) (10/3)^(1/4) * sqrt(2) |h| / (omega_hat^(3/2) sqrt(sigma_axis))   (the O(b^(1/4)) shift dropped).
As tau -> infinity the smaller-slope data should tend to the oval (2) of NEAR_EXTREMAL.md,
C0 nu^2 = -mu sqrt(1 + 2 mu/15), C0 = sqrt(30)/pi (RATIO_INTERLACING.md eq. (10), quoted by the survey),
and the larger-slope data to the double end D = (-15/2, 0). The seed (tau = 15/4) maps to (-5, 0).

For each tau the script returns the closed limiting curve in the full axis plane (left data of both
orientations, both signs of h; symmetric under nu -> -nu) and tests the scaled collar: whether the curves
are star-shaped about the centre (-5, 0) and nested (radial graphs, increasing radius as tau grows).

Run:  python3 ho_limit.py OUTDIR          (limiting curves, star-shape and nesting test)
      python3 ho_limit.py OUTDIR tube     (limiting normal-tube collar, ho_limit_tube.txt)
"""
import math
import pathlib
import sys

import numpy as np

import exp2_limit as L

C0 = math.sqrt(30)/math.pi
KNU = 2*(10/3)**0.25          # sqrt(2) (10/3)^(1/4) * sqrt(2)


def curve(tau, npts=40):
    om, dmin, dmax, pts = L.limit_circle(tau, npts=npts)
    rows = []
    for p in pts:
        for side in ('L', 'R'):
            sig = p['sig' + side]
            mu_bd = p['mu' + side]
            mu = (mu_bd - 2.5*(1 + om**2))/om**2
            nu = KNU*abs(p['h'])/(om**1.5*math.sqrt(sig))
            rows.append((p['phi'], side, sig, mu, nu, p['rho']))
    return om, rows


def closed_curve(rows):
    """Upper half (nu >= 0): smaller-slope data from the Kerr vertex to the symmetric point, then the
    larger-slope data back to the other Kerr vertex. Returned as an ordered polyline, then mirrored."""
    sm, lg = [], []
    for phi, side, sig, mu, nu, rho in rows:
        pass
    # for each point, decide which side is the smaller slope
    by_phi = {}
    for phi, side, sig, mu, nu, rho in rows:
        by_phi.setdefault(phi, {})[side] = (sig, mu, nu)
    phis = sorted(by_phi)                       # 0 ... pi/2
    for phi in phis:
        a, b = by_phi[phi]['L'], by_phi[phi]['R']
        s, l = (a, b) if a[0] <= b[0] else (b, a)
        sm.append(s[1:])
        lg.append(l[1:])
    sm = np.array(sm)[::-1]                     # Kerr (phi = pi/2) -> symmetric point (phi = 0)
    lg = np.array(lg)                           # symmetric point -> Kerr
    upper = np.vstack([sm, lg[1:]])
    lower = upper[::-1].copy()
    lower[:, 1] *= -1
    return np.vstack([upper, lower[1:]]), sm, lg


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path('.')
    out.mkdir(parents=True, exist_ok=True)
    taus = [3.9, 4.5, 6.0, 9.0, 13.0, 17.3, 25.0, 40.0, 70.0, 150.0, 400.0]
    lines = ['# limiting order sets in the scaled axis plane (floating point)',
             '# tau  omega_hat  eps_inf  mu_Kerr_small  mu_Kerr_large  nu_sym  star(-5,0)  max|C0 nu^2 + H(mu)| of the smaller-slope data with mu >= -6.5 (0 on the oval)']
    curves = {}
    for tau in taus:
        om, rows = curve(tau)
        C, sm, lg = closed_curve(rows)
        curves[tau] = (om, C, sm, lg)
        ang = np.unwrap(np.arctan2(C[:, 1], C[:, 0] + 5))
        star = bool(np.all(np.diff(ang) > -1e-12) or np.all(np.diff(ang) < 1e-12))
        far = sm[:, 0] >= -6.5                    # away from the double end D
        res = (C0*sm[far, 1]**2 + sm[far, 0]*np.sqrt(np.maximum(1 + 2*sm[far, 0]/15, 0))) if far.any() else np.array([np.nan])
        lines.append('%7.2f %.4f %.4e %+.4f %+.4f %.4f %d %.3e' % (
            tau, om, math.exp(-math.pi*om), sm[0, 0], lg[-1, 0], sm[-1, 1], star, np.max(np.abs(res))))
    # nestedness: radius along fixed angles from (-5, 0) must increase with tau
    angs = np.linspace(-math.pi + 0.05, math.pi - 0.05, 181)
    R = []
    for tau in taus:
        om, C, sm, lg = curves[tau]
        a = np.arctan2(C[:, 1], C[:, 0] + 5)
        r = np.hypot(C[:, 1], C[:, 0] + 5)
        o = np.argsort(a)
        R.append(np.interp(angs, a[o], r[o]))
    R = np.array(R)
    nested = bool(np.all(np.diff(R, axis=0) > 0))
    lines.append('# nested (radius from (-5,0) increasing in tau at 181 angles): %s; min radius gap %.3e'
                 % (nested, float(np.min(np.diff(R, axis=0)))))
    (out / 'ho_limit.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))
    np.save(out / 'ho_limit_curves.npy', np.array([(t, curves[t][0], curves[t][1]) for t in taus], dtype=object),
            allow_pickle=True)


if __name__ == '__main__' and not (len(sys.argv) > 2 and sys.argv[2] == 'tube'):
    main()


def oval_points(nn=400):
    """The oval (2), upper arc from (0,0) to D, with unit inward normals and radius of curvature."""
    t = np.linspace(0, 1, nn)
    mu = -7.5*(1 - np.cos(np.pi*t/2)**1)          # denser near (0, 0)
    mu = -7.5*t**2
    nu = np.sqrt(np.maximum(-mu*np.sqrt(np.maximum(1 + 2*mu/15, 0)), 0)/C0)
    X = np.c_[mu, nu]
    T = np.gradient(X, axis=0)
    T /= np.linalg.norm(T, axis=1)[:, None]
    N = np.c_[-T[:, 1], T[:, 0]]                  # inward for the upper arc traversed towards D
    s = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(X, axis=0), axis=1))])
    kap = np.abs(np.gradient(np.unwrap(np.arctan2(T[:, 1], T[:, 0])), s))
    return X, N, s, kap


def normal_reach(fs=(0.5, 0.8, 1.0), taus=None, mu_cut=-6.5):
    """Limiting normal-tube collar: for each tau, the inward normal distance from the oval to the
    limiting order set (smaller-slope data), versus f * radius of curvature, on the arc mu >= mu_cut."""
    X, N, s, kap = oval_points()
    keep = X[:, 0] >= mu_cut
    taus = taus or [15, 17.3, 20, 25, 30, 40, 55, 70, 100, 150, 250, 400, 800]
    res = []
    for tau in taus:
        om, rows = curve(tau, npts=50)
        C, sm, lg = closed_curve(rows)
        P = C                                     # the whole closed limiting curve
        worst = {f: np.inf for f in fs}
        dist = []
        for i in np.where(keep)[0]:
            # intersection of the normal line X + t N (t > 0) with the polyline P
            best = np.inf
            for a, b in zip(P[:-1], P[1:]):
                M = np.array([N[i], a - b]).T
                if abs(np.linalg.det(M)) < 1e-14:
                    continue
                t, u = np.linalg.solve(M, a - X[i])
                if t > 0 and -1e-12 <= u <= 1 + 1e-12:
                    best = min(best, t)
            dist.append(best)
            for f in fs:
                worst[f] = min(worst[f], f/max(kap[i], 1e-12) - best)
        res.append((tau, math.exp(-math.pi*om), worst, float(np.max(np.array(dist)*kap[keep]))))
    return res


if __name__ == '__main__' and len(sys.argv) > 2 and sys.argv[2] == 'tube':
    rows = normal_reach()
    txt = ['# limiting normal-tube collar on the oval arc mu >= -6.5 (floating point): max over the arc of',
           '# (normal distance to the limiting order set) x (curvature of the oval), and the margin',
           '# min (f rho - distance) for tube factors f; the collar needs margin > 0.',
           '# tau eps_inf max(d kappa) margin(f=0.5) margin(f=0.8) margin(f=1)']
    for tau, eps, w, mx in rows:
        txt.append('%7.1f %.3e %.3f %+.3f %+.3f %+.3f' % (tau, eps, mx, w[0.5], w[0.8], w[1.0]))
    (pathlib.Path(sys.argv[1]) / 'ho_limit_tube.txt').write_text('\n'.join(txt) + '\n')
    print('\n'.join(txt))
