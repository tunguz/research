"""FLOATING POINT: Green's functions of the limit operator L0 = d^2/dr^2 - q(r) (Lame n = 3, B = 0) and
the size of the explicit constants along the limiting circle.

G1  Cauchy (initial-value) kernel  G_c(r, s) = [Y(r) q'(s) - Y(s) q'(r)] / a0,  a0 = (1 - d0^2)/2:
    u(r) = int_0^r G_c(r, s) f(s) ds solves u'' - q u = f, u(0) = u'(0) = 0 (checked against the ODE).
G2  On the limiting circle (points (d0, phi) with H = pi omega, nodal interval I = [-s_-, s_+]):
    sup over I x I of |G_c|, sup_I |Y|, sup_I |q'|, the second Dirichlet eigenvalue E1(I) of
    -d^2/dr^2 + q on I (the first is 0, eigenfunction z; ||reduced Dirichlet Green operator||_{L2} = 1/E1(I)),
    and |grad_(d0,phi) H| (finite differences of the closed forms) for comparison with the certified
    band margins of limit_band_table.txt.
G3  Near the seed (d0 -> -1, m -> 0): the variation of H along the circle, H(d0, 0) - R0(d0) (it is about
    2m), against the width of the gap above E = 0, E4 = (2 sqrt(1 - m + 4 m^2) - 2 + m)/(4 sqrt(1 - m + m^2))
    (about (15/16) m^2): the gap closes faster than the circle degenerates.
G4  Legendre coefficients (orthonormal basis) of the slow limit function M = sqrt(j) U at one circle
    point, against the endpoint prediction from the closed form: M = M(-1) + M1 sqrt(1 + y) + ... with
    M1 = sqrt(2) sqrt(j(0)) U_theta(0), U_theta(0) = (5/2) omega^3 q'(-s_-), j(0) = omega z'(-s_-), and the
    mirror term at y = +1;  normalized coefficients decay like i^(-5/2) (not only i^(-3/2)).
G5  The reduced (generalized) Dirichlet Green function on the nodal interval I = [a, b] = [-s_-, s_+] at B = 0,
    where 0 is the lowest Dirichlet eigenvalue (eigenfunction z, zh = z/||z||):
      Gt(r, s) = -(1/(a0 z0)) { 1[r > s] (z(s) q'(r) - z(r) q'(s)) - zh(s) (q'(r) Z1(r) - z(r) Q1(r)) } + c(s) z(r),
      Z1(r) = int_a^r z zh,  Q1(r) = int_a^r q' zh,  c(s) fixed by int Gt(r, s) zh(r) dr = 0,
    solves Gt'' - q Gt = delta_s - zh(r) zh(s), Gt = 0 at both ends (v = -q'/(a0 z0) has W(z, v) = 1).
    Check: its L2 operator norm equals 1/E1(I) and it inverts L0 on the complement of z.
Run: python -B lame_green.py [G5]   (writes lame_green.txt here; about 3 minutes on one core; G5 alone
     appends to lame_green_g5.txt)
"""
import math
import os
import sys

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import eval_legendre, roots_legendre

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lame_core import Orbit  # noqa: E402

mp.mp.dps = 20
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    OUT.append(s)


def G1():
    o = Orbit(mp.mpf('0.2'))
    a0 = float(o.a0)
    f = lambda s: math.cos(1.7 * s) + 0.3 * s
    rr = np.linspace(0, 6, 61)
    Yv = np.array([float(o.Y(mp.mpf(r))) for r in rr])
    qpv = np.array([float(o.qp(mp.mpf(r))) for r in rr])
    # u(r) by the kernel, with a fine quadrature (closed forms on a fine grid)
    sg = np.linspace(0, 6, 1201)
    Ys = np.array([float(o.Y(mp.mpf(s))) for s in sg])
    qps = np.array([float(o.qp(mp.mpf(s))) for s in sg])
    fs = np.array([f(s) for s in sg])
    from scipy.integrate import cumulative_simpson
    A = cumulative_simpson(qps * fs, x=sg, initial=0)
    Bc = cumulative_simpson(Ys * fs, x=sg, initial=0)
    uk = (np.interp(rr, sg, Ys) * np.interp(rr, sg, A) - np.interp(rr, sg, qps) * np.interp(rr, sg, Bc)) / a0

    def rhs(r, v):
        q, p, u, up = v
        return [p, 0.5 * (q * q - 1), up, q * u + f(r)]
    s = solve_ivp(rhs, (0, 6), [0.2, 0, 0, 0], method='DOP853', rtol=1e-12, atol=1e-14, t_eval=rr)
    say('G1 Cauchy kernel G_c(r,s) = [Y(r) q\'(s) - Y(s) q\'(r)]/a0 (d0 = 0.2, f = cos 1.7s + 0.3 s): '
        'max |u_kernel - u_ODE| on [0, 6] = %.1e (max |u| = %.2f)' % (np.max(np.abs(uk - s.y[2])), np.max(np.abs(s.y[2]))))


def circle_point(tau, frac):
    """Point of the limiting quarter circle at level tau with d0 = d_min + frac (d_max - d_min)
    (the circle is a graph over d0, BOUNDED_DEFICIT section 3); returns (d0, t, phi, omega)."""
    omega = (4 * mp.mpf(tau) / 15) ** mp.mpf('0.25')
    goal = mp.pi * omega
    dmin = brentq(lambda d: float(2 * Orbit(mp.mpf(d)).s_of_t(0) - goal), -0.999999, 0.98, xtol=1e-14)
    dmax = brentq(lambda d: float(Orbit(mp.mpf(d)).R0 - goal), -0.999999, 0.99, xtol=1e-14)
    d0 = mp.mpf(dmin + frac * (dmax - dmin))
    if frac <= 0:
        return d0, mp.mpf(0), 0.0, omega
    if frac >= 1:
        return d0, mp.inf, math.pi / 2, omega
    o = Orbit(d0)
    phi = brentq(lambda p: float(o.H(mp.tan(p)) - goal), 1e-9, math.pi / 2 - 1e-9, xtol=1e-13)
    return d0, mp.tan(phi), phi, omega


def dirichlet_E1(o, sl, sr, E0hint=0.0):
    """Second Dirichlet eigenvalue of -d^2 + q on [sl, sr] by shooting (counts zeros)."""
    d0 = float(o.d0)
    ql, qpl = float(o.q(mp.mpf(sl))), float(o.qp(mp.mpf(sl)))

    def end(E):
        def rhs(r, v):
            q, p, y, yp = v
            return [p, 0.5 * (q * q - 1), yp, (q - E) * y]
        s = solve_ivp(rhs, (sl, sr), [ql, qpl, 0, 1], method='DOP853', rtol=1e-11, atol=1e-13)
        return s.y[2, -1]
    # bracket the second root: end(E) changes sign at E = 0 (ground state) and at E1 > 0
    Es = np.linspace(0.02, 12, 300)
    vals = [end(E) for E in Es]
    for i in range(len(Es) - 1):
        if vals[i] * vals[i + 1] < 0:
            return brentq(end, Es[i], Es[i + 1], xtol=1e-12)
    return float('nan')


def G2():
    say('')
    say('G2 constants along the limiting circle (FLOATING POINT).  Columns: tau | (d0-d_min)/(d_max-d_min) | phi/(pi/2) | d0 | s_- | s_+ | '
        'sup|Y| on I | sup|q\'| on I | sup_{IxI}|G_c| | E1(I) (2nd Dirichlet eigenvalue) | |grad_(d0,phi) H|')
    for tau in ['4', '4.5', '6', '10', '20', '30', '50']:
        for frac in [0.0, 0.25, 0.5, 0.75, 0.95]:
            d0, t, phi, omega = circle_point(tau, frac)
            o = Orbit(d0)
            sp_, sm_ = float(o.s_of_t(t)), float(o.s_of_t(-t))
            rr = np.linspace(-sm_, sp_, 241)
            Yv = np.array([float(o.Y(mp.mpf(abs(r)))) for r in rr])          # Y even
            qpv = np.array([float(o.qp(mp.mpf(r))) for r in rr])
            a0 = float(o.a0)
            Gc = np.abs(np.outer(Yv, qpv) - np.outer(qpv, Yv)) / a0
            E1 = dirichlet_E1(o, -sm_, sp_)
            # gradient of H in (d0, phi) by central differences of the closed forms
            hd, hp = mp.mpf('1e-7'), mp.mpf('1e-7')
            Hf = lambda d, p: Orbit(d).H(mp.tan(p))
            Hd = (Hf(d0 + hd, phi) - Hf(d0 - hd, phi)) / (2 * hd)
            Hp = (Hf(d0, phi + hp) - Hf(d0, phi - hp)) / (2 * hp) if phi > 0 else mp.mpf(0)
            say('%s | %.2f | %.4f | %+.6f | %.4f | %.4f | %.3f | %.3f | %.3f | %.4f | %.4f' % (
                tau, frac, phi / (math.pi / 2), float(d0), sm_, sp_, np.max(np.abs(Yv)), np.max(np.abs(qpv)), np.max(Gc), E1,
                float(mp.sqrt(Hd ** 2 + Hp ** 2))))


def G3():
    say('')
    say('G3 near the seed: d0 | m | H(d0,0) - R0(d0) | E4 (gap above 0) | ratio | (H(d0,0)-R0)/m | E4/m^2')
    for d0 in ['-0.999', '-0.995', '-0.99', '-0.98', '-0.95', '-0.9', '-0.8', '-0.6']:
        o = Orbit(mp.mpf(d0))
        dH = o.H(0) - o.R0
        m = o.m
        E4 = (2 * mp.sqrt(1 - m + 4 * m * m) - 2 + m) / (4 * mp.sqrt(1 - m + m * m))
        say('%s | %.6e | %.6e | %.6e | %.6f | %.6f | %.6f' % (d0, m, dH, E4, dH / E4, dH / m, E4 / m ** 2))


def G4(tau='10', frac=0.5, nmax=400):
    say('')
    d0, t, phi, omega = circle_point(tau, frac)
    o = Orbit(d0)
    sp_, sm_ = o.s_of_t(t), o.s_of_t(-t)
    area = o.area(t)
    z0 = 2 * omega / area
    z = lambda r: z0 * (o.Y(abs(r)) + t * o.qp(r))
    zp = lambda r: z0 * (mp.sign(r) * o.Yp(abs(r)) + t * (o.q(r) ** 2 - 1) / 2)
    # Gauss-Legendre in theta on [0, pi] (integrand analytic in theta)
    N = 1400
    xg, wg = roots_legendre(N)
    th = (xg + 1) * math.pi / 2
    wth = wg * math.pi / 2
    Mv = np.empty(N)
    for i, T in enumerate(th):
        r = omega * mp.mpf(T) - sm_
        j = z(r) / mp.sin(T)
        U = mp.mpf(5) / 2 * (omega ** 2 * o.q(r) + 1)
        Mv[i] = float(mp.sqrt(j) * U)
    y = -np.cos(th)
    jac = np.sin(th)
    coef = np.array([math.sqrt((2 * n + 1) / 2) * np.sum(wth * jac * Mv * eval_legendre(n, y)) for n in range(nmax + 1)])
    # prediction from the endpoint expansions
    jL = omega * zp(-sm_)
    jR = -omega * zp(sp_)
    UthL = mp.mpf(5) / 2 * omega ** 3 * o.qp(-sm_)
    UthR = mp.mpf(5) / 2 * omega ** 3 * o.qp(sp_)
    M1L = math.sqrt(2) * float(mp.sqrt(jL) * UthL)          # M ~ M(-1) + M1L sqrt(1+y)
    M1R = -math.sqrt(2) * float(mp.sqrt(jR) * UthR)         # M ~ M(+1) + M1R sqrt(1-y)  (theta -> pi - theta)

    def In(n):   # int_{-1}^1 (1 - y)^(1/2) P_n(y) dy
        return float(2 ** mp.mpf(1.5) * mp.gamma(1.5) ** 2 / (mp.gamma(n + 2.5) * mp.gamma(1.5 - n)))
    say('G4 Legendre coefficients of M = sqrt(j) U (orthonormal basis), tau = %s, d0 = %.6f, phi = %.4f pi/2' % (
        tau, float(d0), phi / (math.pi / 2)))
    say('G4   endpoint coefficients from the closed form: M1(-1) = %.6f, M1(+1) = %.6f' % (M1L, M1R))
    say('G4   n | coef_n | predicted (sqrt endpoint terms) | ratio')
    for n in [20, 40, 80, 120, 160, 200, 240, 280, 320, 360, 400]:
        pred = math.sqrt((2 * n + 1) / 2) * In(n) * (M1R + (-1) ** n * M1L)
        say('G4   %d | %+.6e | %+.6e | %.5f' % (n, coef[n], pred, coef[n] / pred))
    nn = np.arange(100, nmax + 1)
    env = np.abs(coef[nn]) / np.abs(M1R + (-1.0) ** nn * M1L)
    p = np.polyfit(np.log(nn), np.log(env), 1)
    say('G4   fitted decay exponent of |coef_n| / |M1R + (-1)^n M1L| over n = 100..%d: %.3f (prediction -2.5)' % (nmax, p[0]))


def G5(tau='10', frac=0.5, n=600):
    d0, t, phi, omega = circle_point(tau, frac)
    o = Orbit(d0)
    sp_, sm_ = o.s_of_t(t), o.s_of_t(-t)
    z0 = 2 * omega / o.area(t)
    a0 = float(o.a0)
    rr = np.linspace(-float(sm_), float(sp_), n)
    h = rr[1] - rr[0]
    zv = np.array([float(z0 * (o.Y(mp.mpf(abs(r))) + t * o.qp(mp.mpf(r)))) for r in rr])
    qpv = np.array([float(o.qp(mp.mpf(r))) for r in rr])
    qv = np.array([float(o.q(mp.mpf(r))) for r in rr])
    w = np.full(n, h)
    w[0] = w[-1] = h / 2
    zh = zv / math.sqrt(np.sum(w * zv * zv))
    from scipy.integrate import cumulative_trapezoid
    Z1 = cumulative_trapezoid(zv * zh, rr, initial=0)
    Q1 = cumulative_trapezoid(qpv * zh, rr, initial=0)
    R, S = np.meshgrid(rr, rr, indexing='ij')
    step = (R > S).astype(float)
    G = -(1 / (a0 * float(z0))) * (step * (np.outer(qpv, zv) - np.outer(zv, qpv))
                                   - np.outer(q1 := (qpv * Z1 - zv * Q1), np.ones(n)) * np.outer(np.ones(n), zh))
    # orthogonality correction c(s) z(r)
    proj = (w * zh) @ G                       # int G(r, s) zh(r) dr, as a function of s
    G = G - np.outer(zv, proj) / np.sum(w * zv * zh)
    # operator norm in L2(I): symmetric weighting
    Wh = np.sqrt(w)
    A = (Wh[:, None] * G) * Wh[None, :]
    sv = np.linalg.svd(A, compute_uv=False)
    E1 = dirichlet_E1(o, -float(sm_), float(sp_))
    # inversion test: f orthogonal to z, u = Gt f should satisfy u'' - q u = f
    f = np.cos(2.3 * rr) + rr
    f = f - zh * np.sum(w * zh * f)
    u = G @ (w * f)
    upp = (u[2:] - 2 * u[1:-1] + u[:-2]) / h ** 2
    res = np.max(np.abs(upp - qv[1:-1] * u[1:-1] - f[1:-1])[n // 10: -n // 10])
    say('G5 tau = %s, d0 = %.6f: reduced Dirichlet Green function on I: L2 norm %.6f, 1/E1(I) = %.6f; '
        'symmetric: %.1e; max |u\'\' - q u - f| (interior, finite differences, f orthogonal to z) = %.1e (max |f| %.2f)' % (
            tau, float(d0), sv[0], 1 / E1, np.max(np.abs(G - G.T)), res, np.max(np.abs(f))))


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'G5':
        for tau in ['4.5', '10', '30']:
            G5(tau)
        with open(os.path.join(HERE, 'lame_green_g5.txt'), 'w') as fh:
            fh.write('# FLOATING POINT, produced by lame_green.py G5\n' + '\n'.join(OUT) + '\n')
        sys.exit(0)
    G1()
    G3()
    G4()
    G2()
    with open(os.path.join(HERE, 'lame_green.txt'), 'w') as fh:
        fh.write('# FLOATING POINT (closed forms at 20 digits, ODE by scipy), produced by lame_green.py\n')
        fh.write('\n'.join(OUT) + '\n')
