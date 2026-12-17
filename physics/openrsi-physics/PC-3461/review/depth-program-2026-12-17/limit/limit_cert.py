"""CERTIFIED point constants of the scaled limit of BOUNDED_DEFICIT.md sections 3-4, on a grid of levels.

For each level tau, omega = (4 tau/15)^(1/4), the limiting circle is the curve H(d0, phi) = pi omega
in the chart (d0, phi), -1 < d0 < 1, 0 <= phi <= pi/2, of eqs. (22)-(23), with
z = cos(phi) Y + sin(phi) q' (t = tan phi), H = s_+ + s_-, s_+ the first positive zero of z and s_-
the first positive zero of z(-r) = cos(phi) Y - sin(phi) q'.  One sign family is the arc
phi in [-pi/2, pi/2]; H is even in phi, so phi in [0, pi/2] is a quarter of the circle.

Certified at each grid level (python-flint arb, outward rounding, validated Taylor flows with
Lagrange remainders, see arb_flow.py; zeros isolated by sign and monotonicity checks):
  1. d_min (H(d_min, 0) = pi omega) and d_max (R0(d_max) = pi omega) to within 1e-10, by a
     certified sign change of the defining function across the stated interval (both functions are
     increasing in d0 by BOUNDED_DEFICIT (24));
  2. the symmetric point: h_0 = h(d_min, 0) (kappa = 16 h^2/pi) and dH/dd0 there;
  3. the vertex (Kerr) data of eq. (25) in closed form: zeta, rho_K = log((1-zeta)/(1+zeta)),
     e = E_1 = D_1 zeta, d tau/d zeta, d e/d zeta and d tau/d e (the vertex transversality of
     BOUNDED_DEFICIT section 3); rho_K is cross-checked against the oscillator at phi = pi/2;
  4. at 75-190 points of the circle (phi midpoints of an adaptive partition), the gradient of the
     limiting level function tau_inf = (15/4)(H/pi)^4 in the observable plane (rho, h), where
     rho = log(sigma_R/sigma_L) and h is the fast amplitude:  |grad|^2 = tau_rho^2 + 4 h^2 tau_eta^2
     (eta = h^2), normalized by the half-axes rho_K and h_0 as in the depth-experiments README.
     The column m(tau) is the minimum of the certified lower bounds at these points.  Between the
     points it is NOT certified; the uniform statement is the (d0, phi) bound of limit_band.py.

Run from this folder:   python -B limit_cert.py SCRATCH [--jobs 3] [--nphi 48] [--taus 4,10]
Writes limit_cert_table.txt here (override with LIMIT_CERT_TABLE) and limit_cert_boxes.json
(all point data) to SCRATCH.
"""
import json
import math
import os
import sys
import time

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from arb_flow import Flow, arb, ctx, interval  # noqa: E402

PI = arb.pi()
IB = [0, 1, 2, 3, 4, 5, 10, 11]      # base quantities q p Y Yp Z Zp IY IZ
I1 = [2, 3, 4, 5, 6, 7, 11, 12]      # their d0-derivatives
I2 = [4, 5, 6, 7, 8, 9, 12, 13]      # their second d0-derivatives


# ----------------------------------------------------------------------------- floating point guides
def fp_osc(d0, r_end):
    def rhs(r, v):
        q, p, Y, Yp = v
        return [p, 0.5 * (q * q - 1), Yp, q * Y]
    return solve_ivp(rhs, (0, r_end), [d0, 0, 1, 0], method='DOP853', rtol=1e-12, atol=1e-14, dense_output=True)


def fp_R0(d0):
    def rhs(r, v):
        return [v[1], 0.5 * (v[0] ** 2 - 1)]

    def ev(r, v):
        return v[1]
    ev.direction = 1
    ev.terminal = True
    s = solve_ivp(rhs, (0, 60), [d0, 0], method='DOP853', rtol=1e-12, atol=1e-14, events=ev)
    return s.t_events[0][0]


def fp_first_zero(f, r_end, start=0.0):
    """First zero of f after start (floating; used only to place certified intervals)."""
    if f(start) <= 0:
        return start
    rr = np.linspace(start, r_end, 800)
    v = np.array([f(r) for r in rr[1:]])
    if v[0] <= 0:
        return brentq(f, start, rr[1], xtol=1e-15)
    idx = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
    i = idx[0] + 1
    return brentq(f, rr[i], rr[i + 1], xtol=1e-14)


def fp_zeros(d0, phis):
    """Floating (s_+, s_-) for one d0 and several phi (one integration)."""
    R0 = fp_R0(d0)
    sol = fp_osc(d0, R0 + 0.2)
    out = []
    for phi in phis:
        c, s = math.cos(phi), math.sin(phi)
        fp = lambda r: c * sol.sol(r)[2] + s * sol.sol(r)[1]
        fm = lambda r: c * sol.sol(r)[2] - s * sol.sol(r)[1]
        sp = 0.0 if c < 1e-15 else fp_first_zero(fp, R0 + 0.1)
        sm = fp_first_zero(fm, R0 + 0.1)
        out.append((sp, sm))
    return out


def fp_H(d0, phi):
    sp, sm = fp_zeros(d0, [phi])[0]
    return sp + sm, sp, sm


def fp_level_d0(phi, goal, lo=-0.99999, hi=0.99):
    return brentq(lambda d: fp_H(d, phi)[0] - goal, lo, hi, xtol=1e-13)


# ----------------------------------------------------------------------------- certified box data
class Box:
    """d0 in the ball m +- w; enclosures by the second-order mean-value form
    X(d) in X(m) + X_d(m) (d - m) + X_dd(box) (d - m)^2 / 2."""

    def __init__(self, m, w, r_end):
        self.m = arb(m)
        self.w = float(w)
        self.d0 = self.m + arb(0, self.w) if w > 0 else self.m
        self.P = Flow(self.m, r_end)
        self.B = Flow(self.d0, r_end) if w > 0 else None
        self.dl = arb(0, self.w)
        self.dl2 = interval(0, self.w * self.w) / 2

    def state(self, S):
        u = self.P.at(S)
        if self.B is None:
            return [u[i] for i in IB]
        v = self.B.at(S, I2)
        return [u[i] + u[j] * self.dl + v[k] * self.dl2 for k, (i, j) in enumerate(zip(IB, I1))]

    def fp_state(self, r):
        u = self.P.at(arb(r), [0, 1, 2, 3])
        return [float(x.mid()) for x in u]


def cert_first_zero(box, c, s, sgn, c_nonneg, guesses):
    """First positive zero of z = c Y + sgn s q' over the box (all d0 in the box, all (c, s) in the
    balls).  guesses: floating zeros at the corners.  Returns an arb ball or raises."""
    def f(S):
        q, p, Y, Yp = box.state(S)[:4]
        return c * Y + sgn * s * p

    def df(S):
        q, p, Y, Yp = box.state(S)[:4]
        return c * Yp + sgn * s * (q * q - 1) / 2

    g0, g1 = min(guesses), max(guesses)
    pad = 0.05 * (g1 - g0) + 1e-9
    for _ in range(8):
        lo, hi = max(g0 - pad, 0.0), g1 + pad
        I = interval(arb(lo), arb(hi))
        ok = df(I).upper() < 0 and f(arb(hi)).upper() < 0
        if ok and lo > 0:
            ok = f(arb(lo)).lower() > 0
        if ok:
            break
        pad *= 3
    else:
        raise RuntimeError('zero not isolated')
    # positivity on (0, lo]
    if lo > 0:
        stack = [(0.0, lo, 0)]
        while stack:
            u, v, dep = stack.pop()
            J = interval(arb(u), arb(v))
            if f(J).lower() > 0:
                continue
            dJ = df(J)
            if dJ.upper() < 0 and f(arb(v)).lower() > 0:
                continue
            if dJ.lower() > 0 and (f(arb(u)).lower() > 0 or (u == 0.0 and c_nonneg)):
                continue
            if dep > 14:
                raise RuntimeError('positivity before the zero not certified')
            mid = 0.5 * (u + v)
            stack += [(u, mid, dep + 1), (mid, v, dep + 1)]
    # refine: f is strictly decreasing on [lo, hi]
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        fm = f(arb(mid))
        if fm.upper() < 0:
            hi = mid
        elif fm.lower() > 0:
            lo = mid
        else:
            break
    return interval(arb(lo), arb(hi))


def evaluate(box, phi_lo, phi_hi, omega_ball=None, guesses=None):
    """Enclosures over d0-box x [phi_lo, phi_hi] (0 <= phi_lo <= phi_hi <= pi/2).
    guesses: list of floating (s_+, s_-) at the corners (computed if not given)."""
    Ph = interval(arb(phi_lo), arb(phi_hi)) if phi_hi > phi_lo else arb(phi_lo)
    c, s = Ph.cos(), Ph.sin()
    if guesses is None:
        d_corners = [float(box.m) - box.w, float(box.m) + box.w] if box.w > 0 else [float(box.m)]
        guesses = []
        for d in d_corners:
            guesses += fp_zeros(d, sorted({phi_lo, phi_hi}))
    gp = [g[0] for g in guesses]
    gm = [g[1] for g in guesses]
    c_nonneg = True        # phi in [0, pi/2]
    Sp = cert_first_zero(box, c, s, +1, c_nonneg, gp)
    Sm = cert_first_zero(box, c, s, -1, c_nonneg, gm)
    q, p, Y, Yp, Z, Zp, IY, IZ = box.state(Sp)
    qm, pm, Ym, Ypm, Zm, Zpm, IYm, IZm = box.state(Sm)
    d0 = box.d0
    # right zero
    qpp = (q * q - 1) / 2
    zp1 = c * Yp + s * qpp
    sp_phi = -(-s * Y + c * p) / zp1
    sp_d = -(c * Z + s * Yp) / zp1
    zp1_phi = -s * Yp + c * qpp
    zp1_d = c * Zp + s * q * Y
    Ap = c * IY + s * (q - d0)
    Ap_phi = -s * IY + c * (q - d0)
    Ap_d = c * IZ + s * (Y - 1)
    # left zero (z(-r) = c Y - s q')
    qppm = (qm * qm - 1) / 2
    zm1 = c * Ypm - s * qppm
    sm_phi = -(-s * Ym - c * pm) / zm1
    sm_d = -(c * Zm - s * Ypm) / zm1
    zm1_phi = -s * Ypm - c * qppm
    zm1_d = c * Zpm - s * qm * Ym
    Am = c * IYm - s * (qm - d0)
    Am_phi = -s * IYm - c * (qm - d0)
    Am_d = c * IZm - s * (Ym - 1)
    H = Sp + Sm
    H_phi = sp_phi + sm_phi
    H_d = sp_d + sm_d
    om = H / PI if omega_ball is None else omega_ball
    tau = 15 * om ** 4 / 4
    tau_d = 15 * om ** 3 * H_d / PI
    tau_phi = 15 * om ** 3 * H_phi / PI
    rho = (zp1 / zm1).log()
    rho_d = zp1_d / zp1 - zm1_d / zm1
    rho_phi = zp1_phi / zp1 - zm1_phi / zm1
    area = Ap + Am
    area_d, area_phi = Ap_d + Am_d, Ap_phi + Am_phi
    g = PI / 8 * om ** 5 * (1 - d0 * d0) / area
    # eta = c g ; with H free (tau varies), omega = H/pi in g
    g_d = g * (5 * H_d / H - 2 * d0 / (1 - d0 * d0) - area_d / area)
    g_phi = g * (5 * H_phi / H - area_phi / area)
    eta = c * g
    eta_d = c * g_d
    eta_phi = -s * g + c * g_phi
    det = rho_d * eta_phi - eta_d * rho_phi
    tau_rho = (tau_d * eta_phi - tau_phi * eta_d) / det
    tau_eta = (rho_d * tau_phi - rho_phi * tau_d) / det
    return dict(H=H, H_d=H_d, H_phi=H_phi, tau=tau, rho=rho, rho_d=rho_d, rho_phi=rho_phi,
                eta=eta, eta_d=eta_d, eta_phi=eta_phi, det=det, tau_rho=tau_rho, tau_eta=tau_eta,
                Sp=Sp, Sm=Sm, area=area)


def adaptive_nodes(curves, nphi, wmax, min_dphi=1e-5):
    """phi nodes on [0, pi/2]: nphi uniform intervals, refined by bisection until every listed
    floating curve phi -> d0 (callables) moves by at most wmax in d0 across each interval.
    Returns (phis, [values of each curve at phis])."""
    phis = list(np.linspace(0, math.pi / 2, nphi + 1))
    vals = [[c(p) for p in phis] for c in curves]
    i = 0
    while i < len(phis) - 1:
        jump = max(abs(v[i + 1] - v[i]) for v in vals)
        if jump > wmax and phis[i + 1] - phis[i] > min_dphi:
            pm = 0.5 * (phis[i] + phis[i + 1])
            phis.insert(i + 1, pm)
            for v, c in zip(vals, curves):
                v.insert(i + 1, c(pm))
        else:
            i += 1
    return phis, vals


def eval_cover(dl, dh, a, b, Rend, depth=0, maxdepth=5):
    """Enclosures covering the box [dl, dh] x [a, b] (dl = dh allowed): one evaluate() call, or,
    when a zero cannot be isolated on the whole box, the union of the four (or two) halves,
    recursively.  Returns a list of evaluate() dictionaries whose boxes cover the given box."""
    mid, w = 0.5 * (dl + dh), 0.5 * (dh - dl)
    try:
        g = fp_zeros(dl, [a, b]) + (fp_zeros(dh, [a, b]) if w > 0 else [])
        return [evaluate(Box(arb(mid), w * (1 + 1e-12) if w > 0 else 0.0, Rend), a, b, guesses=g)]
    except RuntimeError:
        if depth >= maxdepth:
            raise
        pm = 0.5 * (a + b)
        ds = [(dl, mid), (mid, dh)] if w > 0 else [(dl, dl)]
        out = []
        for u, v in ds:
            for p, q in ((a, pm), (pm, b)):
                out += eval_cover(u, v, p, q, Rend, depth + 1, maxdepth)
        return out


# ----------------------------------------------------------------------------- closed-form vertex (25)
def T_zeta(z):
    m = 2 * z / (1 + z)
    K = PI / (2 * arb(1).agm((1 - m).sqrt()))
    return 2 * K / (1 + z).sqrt()


def vertex(omega):
    """zeta with (T_zeta/pi)^4 (1 + 3 zeta^2) = omega^4; certified by bisection (monotone, (25))."""
    f = lambda z: (T_zeta(z) / PI) ** 4 * (1 + 3 * z * z) - omega ** 4
    lo, hi = arb(0), arb('0.999')
    if not (f(lo).upper() < 0 and f(hi).lower() > 0):
        raise RuntimeError('vertex bracket')
    for _ in range(110):
        mid = (lo + hi) / 2
        fm = f(mid)
        if fm.upper() < 0:
            lo = mid
        elif fm.lower() > 0:
            hi = mid
        else:
            break
    zeta = lo.union(hi)
    D1 = (T_zeta(zeta) / PI) ** 2
    E1 = D1 * zeta
    # d tau/d zeta and d e/d zeta are enclosed in level_cert from T_zeta_prime (validated quadrature).
    return zeta, D1, E1


def T_zeta_prime(z, n=2000):
    """Enclosure of T'(z) = -1/2 int_0^pi cos v (1 + z cos v)^(-3/2) dv by a validated midpoint
    rule on n panels: the integrand's value on each panel is enclosed by interval evaluation."""
    acc = arb(0)
    hpan = PI / n
    for k in range(n):
        V = interval(hpan * k, hpan * (k + 1))
        acc += (V.cos() * (1 + z * V.cos()) ** (-1.5))
    return -acc * hpan / 2


# ----------------------------------------------------------------------------- per-level certification
def level_cert(tau_str, nphi=96):
    t0 = time.time()
    tau = arb(tau_str)
    omega = (4 * tau / 15) ** arb('0.25')
    goal = PI * omega
    gf = float(goal.mid())
    out = dict(tau=tau_str, omega=omega.str(15, radius=True))
    # 1. d_min and d_max
    dmin_f = brentq(lambda d: fp_H(d, 0.0)[0] - gf, -0.999999, 0.99, xtol=1e-14)
    dmax_f = brentq(lambda d: fp_R0(d) - gf, -0.999999, 0.99, xtol=1e-14)
    eps = 1e-10
    res = []
    for d in (dmin_f - eps, dmin_f + eps):
        bx = Box(arb(d), 0.0, fp_R0(d) + 0.3)
        e = evaluate(bx, 0.0, 0.0)
        res.append(e)
    assert res[0]['H'].upper() < goal.lower() and res[1]['H'].lower() > goal.upper(), 'd_min bracket'
    out['d_min'] = [dmin_f - eps, dmin_f + eps]
    # symmetric point data from the left bracket point
    e0 = res[1]
    out['H_d_sym'] = e0['H_d'].str(6, radius=True)
    out['h0'] = (e0['eta'].sqrt()).str(8, radius=True)
    h0 = e0['eta'].sqrt()
    res = []
    for d in (dmax_f - eps, dmax_f + eps):
        bx = Box(arb(d), 0.0, fp_R0(d) + 0.3)
        e = evaluate(bx, math.pi / 2, math.pi / 2)
        res.append(e)
    PIh = PI / 2
    assert res[0]['H'].upper() < goal.lower() and res[1]['H'].lower() > goal.upper(), 'd_max bracket'
    out['d_max'] = [dmax_f - eps, dmax_f + eps]
    out['rhoK_osc'] = res[0]['rho'].str(10, radius=True)
    # 4. closed-form vertex
    zeta, D1, E1 = vertex(omega)
    Tp = T_zeta_prime(zeta)
    Tz = T_zeta(zeta)
    # tau along the affine family: tau = (15/4) (T/pi)^4 (1 + 3 zeta^2)
    dtau_dz = arb(15) / 4 * (4 * (Tz / PI) ** 3 * Tp / PI * (1 + 3 * zeta ** 2) + (Tz / PI) ** 4 * 6 * zeta)
    de_dz = 2 * Tz * Tp / PI ** 2 * zeta + (Tz / PI) ** 2
    rhoK = ((1 - zeta) / (1 + zeta)).log()
    out.update(zeta=zeta.str(12, radius=True), rhoK=rhoK.str(12, radius=True), e_vertex=E1.str(10, radius=True),
               dtau_dzeta=dtau_dz.str(6, radius=True), de_dzeta=de_dz.str(6, radius=True),
               dtau_de_vertex=(dtau_dz / de_dz).str(6, radius=True))
    rhoK = abs(rhoK)
    # 2-3. cover of the quarter circle by phi boxes
    curve = lambda ph: (fp_level_d0(ph, gf, lo=dmin_f - 1e-9, hi=dmax_f + 1e-9) if 0 < ph < math.pi / 2 else
                        (dmin_f if ph == 0 else dmax_f))
    phis, (dfp,) = adaptive_nodes([curve], nphi, 0.01)
    nphi = len(phis) - 1
    boxes = []
    marg_pt = []
    for i in range(nphi):
        a, b = phis[i], phis[i + 1]
        d1, d2 = min(dfp[i], dfp[i + 1]), max(dfp[i], dfp[i + 1])
        Rend = fp_R0(min(d2 + 0.05, 0.99)) + 0.3
        # normalized observable-plane margin at the point of the circle with phi = midpoint
        # (certified at that point: tight enclosures, point data)
        pm = 0.5 * (a + b)
        dm = fp_level_d0(pm, gf, lo=d1 - 1e-6, hi=d2 + 1e-6) if 0 < pm < math.pi / 2 else d1
        ep = evaluate(Box(arb(dm), 0.0, Rend), pm, pm)
        nrm2 = (rhoK * ep['tau_rho']) ** 2 + 4 * h0 ** 2 * ep['eta'] * ep['tau_eta'] ** 2
        mpt = nrm2.sqrt()
        boxes.append(dict(centre=[dm, pm], H_centre=ep['H'].str(12, radius=True),
                          rho_c=ep['rho'].str(8, radius=True), h_c=ep['eta'].sqrt().str(8, radius=True),
                          H_d=ep['H_d'].str(8, radius=True), H_phi=ep['H_phi'].str(8, radius=True),
                          tau_rho_c=ep['tau_rho'].str(8, radius=True), tau_eta_c=ep['tau_eta'].str(8, radius=True),
                          margin_norm_c=mpt.str(8, radius=True)))
        marg_pt.append(float(mpt.lower()))
    out.update(n_points=nphi, margin_norm_pts=min(marg_pt), seconds=round(time.time() - t0, 1))
    return out, boxes


def _work(args):
    tau_str, nphi = args
    try:
        return level_cert(tau_str, nphi)
    except Exception as err:          # report, do not hide
        return dict(tau=tau_str, error=repr(err)), []


TAUS = ['3.8', '4', '4.25', '4.5', '5', '6', '8', '10', '12.5', '15', '17.5', '20', '25', '30', '35', '40', '50',
        '60', '64']


def main():
    scratch = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith('-') else os.environ.get('SCRATCH', '.')
    jobs = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 3
    nphi = int(sys.argv[sys.argv.index('--nphi') + 1]) if '--nphi' in sys.argv else 96
    taus = sys.argv[sys.argv.index('--taus') + 1].split(',') if '--taus' in sys.argv else TAUS
    from multiprocessing import get_context
    with get_context('spawn').Pool(jobs) as pool:
        results = pool.map(_work, [(t, nphi) for t in taus])
    rows, allboxes = [], {}
    for out, boxes in results:
        rows.append(out)
        allboxes[out['tau']] = boxes
    with open(os.path.join(scratch, 'limit_cert_boxes.json'), 'w') as fh:
        json.dump(dict(rows=rows, boxes=allboxes), fh, indent=1)
    lines = ['# CERTIFIED limit-side constants (arb, prec %d bits), produced by limit_cert.py' % ctx.prec,
             '# tau | omega | d_min encl. | d_max encl. | n points |'
             ' normalized margin m(tau): min of the certified lower bounds at the box-centre points | rho_K | h0 | dtau/de at vertex | dH/dd0 at sym. point | s']
    for r in rows:
        if 'error' in r:
            lines.append('%s  ERROR %s' % (r['tau'], r['error']))
            continue
        lines.append('%s | %s | [%.12f, %.12f] | [%.12f, %.12f] | %d | %.4g | %s | %s | %s | %s | %s' % (
            r['tau'], r['omega'], *r['d_min'], *r['d_max'], r['n_points'],
            r['margin_norm_pts'], r['rhoK'], r['h0'], r['dtau_de_vertex'], r['H_d_sym'], r['seconds']))
    txt = '\n'.join(lines) + '\n'
    out_txt = os.environ.get('LIMIT_CERT_TABLE', os.path.join(HERE, 'limit_cert_table.txt'))
    with open(out_txt, 'w') as fh:
        fh.write(txt)
    print(txt)


if __name__ == '__main__':
    main()
