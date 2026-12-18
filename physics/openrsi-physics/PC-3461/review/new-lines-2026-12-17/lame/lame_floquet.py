"""FLOATING POINT checks of the Lame (n = 3) structure of the Jacobi operator of the limit oscillator.

Operator: L_E z = -z'' + q(r) z - E z on the real line, q = 12 wp(r + w1 + w3; 1/12, g3(d0)) with
period T = 2 R0; Weierstrass spectral parameter B = -E (z'' = (12 wp + B) z).
Checks, for several d0:
  F1  lattice: g2 = 1/12 and g3 = d0 (d0^2 - 3)/432 from the arb lattice (1, tau = iK'/K) rescaled by
      2 w1 = 2 R0;  q(r) = 12 wp(r + w1 + w3) and J(r) = -12 [zeta(r + w2) - zeta(w2)] against the
      Jacobi closed forms of lame_core.py.
  F2  band edges: the 7 roots of P7 (lame_symbolic.py) give Hill discriminant Delta = +-2 (ODE
      monodromy over one period); a scan of Delta on a fine E-grid finds |Delta| > 2 only below E0
      and inside the three predicted gaps (finite-gap property: all further gaps closed);
      E = 0 is the lower edge of the second gap, and dDelta/dE(0) = (16/5)(4 - d0^2) R0'(d0)^2.
  F3  Hermite-Halphen solutions  psi(u) = prod_j sigma(u - b_j)/sigma(u)^3 exp(u sum_j zeta(b_j)),
      wp(b_j) = roots of the squared-eigenfunction polynomial F(wp; B), signs b_j = +-a_j chosen
      so that psi solves the equation; Floquet multiplier exp(2 sum_j (w1 zeta(b_j) - eta1 b_j))
      against the ODE monodromy, and the propagated (psi, psi') against the closed form.
  F4  Gelfand-Dikii: diagonal of the resolvent kernel in a gap, G(r, r; E) = F(wp(u); B)/sqrt(P7(B)),
      against the kernel built from the ODE Floquet solutions.
Run: python -B lame_floquet.py   (writes lame_floquet.txt here)
"""
import os
import sys

import mpmath as mp
import numpy as np
from flint import acb, arb, ctx
from scipy.integrate import solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lame_core import Orbit  # noqa: E402

ctx.prec = 120
mp.mp.dps = 30
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    OUT.append(s)


def C(x):
    return complex(float(x.real.mid()), float(x.imag.mid()))


class Lattice:
    def __init__(self, d0):
        self.o = o = Orbit(d0)
        self.d0 = float(d0)
        self.w1 = acb(arb(mp.nstr(o.R0, 35)))
        self.w3 = acb(0, arb(mp.nstr(o.w3, 35)))
        self.s = 2 * self.w1
        self.tau = self.w3 / self.w1
        self.w2 = self.w1 + self.w3
        self.eta1 = self.zeta(self.w1)
        self.zw2 = self.zeta(self.w2)

    def wp(self, u):
        return (u / self.s).elliptic_p(self.tau) / self.s ** 2

    def zeta(self, u):
        return (u / self.s).elliptic_zeta(self.tau) / self.s

    def sigma(self, u):
        return (u / self.s).elliptic_sigma(self.tau) * self.s

    def inv_p(self, p):
        return (acb(p) * self.s ** 2).elliptic_inv_p(self.tau) * self.s

    def invariants(self):
        g2, g3 = acb.elliptic_invariants(self.tau)
        return g2 / self.s ** 4, g3 / self.s ** 6


def P7(B, d0):
    return B * (16 * B ** 2 - 8 * B * d0 + 5 * d0 ** 2 - 20) * (
        256 * B ** 4 + 128 * B ** 3 * d0 - 16 * B ** 2 * d0 ** 2 - 352 * B ** 2 + 40 * B * d0 ** 3
        - 280 * B * d0 + 25 * d0 ** 4 - 50 * d0 ** 2 + 25) / 51840000


def Fcoef(B):
    """F(P; B) = P^3 + a2 P^2 + a1 P + a0 at g2 = 1/12 (lame_symbolic.py S4); g3 enters a0."""
    return lambda g3: [1.0, -B / 5, 2 * B * B / 75 - 1 / 48, -B ** 3 / 225 + B / 180 - g3 / 4]


def band_edges(d0):
    roots = np.roots(np.polymul([16, -8 * d0, 5 * d0 ** 2 - 20],
                                [256, 128 * d0, -16 * d0 ** 2 - 352, 40 * d0 ** 3 - 280 * d0, 25 * d0 ** 4 - 50 * d0 ** 2 + 25]))
    Bs = sorted([0.0] + [float(x.real) for x in roots])
    return sorted(-b for b in Bs)


def monodromy(o, E):
    T = 2 * float(o.R0)
    d0 = float(o.d0)

    def rhs(r, v):
        q, p, y1, y1p, y2, y2p = v
        return [p, 0.5 * (q * q - 1), y1p, (q - E) * y1, y2p, (q - E) * y2]
    s = solve_ivp(rhs, (0, T), [d0, 0, 1, 0, 0, 1], method='DOP853', rtol=1e-12, atol=1e-14)
    v = s.y[:, -1]
    return np.array([[v[2], v[4]], [v[3], v[5]]])


def check_lattice(L):
    o = L.o
    g2, g3 = L.invariants()
    say('F1 d0 = %.2f: g2 - 1/12 = %.1e, g3 - d0(d0^2-3)/432 = %.1e' % (
        L.d0, abs(C(g2) - 1 / 12), abs(C(g3) - L.d0 * (L.d0 ** 2 - 3) / 432)))
    err_q = err_J = 0
    for r in np.linspace(0.05, 2 * float(o.R0) - 0.05, 9):
        u = acb(r) + L.w2
        qW = 12 * L.wp(u)
        JW = -12 * (L.zeta(u) - L.zw2)
        err_q = max(err_q, abs(C(qW) - float(o.q(mp.mpf(r)))))
        err_J = max(err_J, abs(C(JW) - float(o.J(mp.mpf(r)))))
    say('F1   |12 wp(r + w2) - q_Jacobi| <= %.1e, |-12 (zeta(r + w2) - zeta(w2)) - J_Jacobi| <= %.1e (9 points)' % (err_q, err_J))


def check_bands(L):
    o = L.o
    d0 = L.d0
    Es = band_edges(d0)
    D = [np.trace(monodromy(o, E)) for E in Es]
    say('F2 d0 = %.2f: band edges E0..E6 =' % d0, ' '.join('%.6f' % e for e in Es))
    say('F2   Delta at the edges =', ' '.join('%+.9f' % x for x in D))
    i0 = int(np.argmin([abs(e) for e in Es]))
    say('F2   E = 0 is edge E%d (lower edge of gap %d: (E%d, E%d) = (%.6f, %.6f)); gap widths:' % (
        i0, (i0 + 1) // 2, i0, i0 + 1, Es[i0], Es[i0 + 1]),
        ' '.join('%.3e' % (Es[2 * k + 2] - Es[2 * k + 1]) for k in range(3)))
    # derivative at 0
    h = 1e-5
    dD = (np.trace(monodromy(o, h)) - np.trace(monodromy(o, -h))) / (2 * h)
    hh = mp.mpf('1e-12')
    R0p = (Orbit(o.d0 + hh).R0 - Orbit(o.d0 - hh).R0) / (2 * hh)
    form = mp.mpf(16) / 5 * (4 - o.d0 ** 2) * R0p ** 2
    say('F2   dDelta/dE(0): ODE FD %.9f, formula (16/5)(4-d0^2)R0\'^2 = %.9f' % (dD, float(form)))
    # scan: where is |Delta| > 2 ?
    grid = np.linspace(Es[0] - 0.5, Es[-1] + 25, 3000)
    vals = np.array([np.trace(monodromy(o, E)) for E in grid])
    outside = np.abs(vals) > 2 + 1e-7
    gaps = [(Es[0] - 1e9, Es[0])] + [(Es[2 * k + 1], Es[2 * k + 2]) for k in range(3)]
    bad = [E for E, flag in zip(grid, outside) if flag and not any(a - 1e-6 <= E <= b + 1e-6 for a, b in gaps)]
    beyond = grid > Es[-1]
    say('F2   scan of %d E-values in [E0-0.5, E6+25]: points with |Delta| > 2 outside the predicted gaps: %d;'
        ' max |Delta| above E6: %.9f (closed gaps touch 2)' % (len(grid), len(bad), np.max(np.abs(vals[beyond]))))
    return Es


def hermite_halphen(L, E):
    o = L.o
    d0 = L.d0
    B = -E
    g3 = d0 * (d0 ** 2 - 3) / 432
    roots = np.roots(Fcoef(B)(g3))
    a = [L.inv_p(acb(complex(p).real, complex(p).imag)) for p in roots]
    M = monodromy(o, E)
    mu_ode = np.linalg.eigvals(M)
    best = []
    T = 2 * float(o.R0)
    for eps in [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]:
        b = [e * x for e, x in zip(eps, a)]
        zb = sum(L.zeta(x) for x in b)

        def logder(r):
            uu = acb(r) + L.w2
            return sum(L.zeta(uu - x) for x in b) - 3 * L.zeta(uu) + zb

        def psi(r):
            uu = acb(r) + L.w2
            val = acb(1)
            for x in b:
                val *= L.sigma(uu - x)
            return val / L.sigma(uu) ** 3 * (uu * zb).exp()
        r0 = 0.3
        p0 = psi(r0)
        v0 = np.array([C(p0), C(p0 * logder(r0))])
        # propagate (psi, psi') from r0 over one period with the ODE (monodromy based at r0)
        def rhs(r, v):
            q, p, y1, y1p, y2, y2p = v
            return [p, 0.5 * (q * q - 1), y1p, (q - E) * y1, y2p, (q - E) * y2]
        qa, qpa = float(o.q(mp.mpf(r0))), float(o.qp(mp.mpf(r0)))
        s = solve_ivp(rhs, (r0, r0 + T), [qa, qpa, 1, 0, 0, 1], method='DOP853', rtol=1e-12, atol=1e-14)
        Mr = np.array([[s.y[2, -1], s.y[4, -1]], [s.y[3, -1], s.y[5, -1]]])
        vT = Mr @ v0
        pT = psi(r0 + T)
        wT = np.array([C(pT), C(pT * logder(r0 + T))])
        err = np.max(np.abs(vT - wT)) / np.max(np.abs(wT))
        mult = (2 * sum(L.w1 * L.zeta(x) - L.eta1 * x for x in b)).exp()
        best.append((err, eps, C(mult)))
    best.sort(key=lambda t: t[0])
    err, eps, mult = best[0]
    dmu = min(abs(mult - m) for m in mu_ode)
    say('F3 d0 = %.2f, E = %+.4f: wp(a_j) = %s; signs %s solve the equation (rel. err of propagated '
        '(psi, psi\') %.1e; other sign classes %.1e); multiplier closed form %.10g%+.10gj, nearest ODE '
        'multiplier differs by %.1e; Delta ODE %.10f' % (
            L.d0, E, ', '.join('%.5g%+.5gj' % (p.real, p.imag) for p in roots), eps, err, best[1][0],
            mult.real, mult.imag, dmu, np.trace(M)))


def gelfand_dikii(L, E):
    o = L.o
    d0 = L.d0
    B = -E
    g3 = d0 * (d0 ** 2 - 3) / 432
    T = 2 * float(o.R0)
    M = monodromy(o, E)
    w, V = np.linalg.eig(M)
    i_dec = int(np.argmin(np.abs(w)))       # |mu| < 1: decays as r -> +inf
    vp, vm = V[:, i_dec], V[:, 1 - i_dec]

    def sol(v, r):
        def rhs(rr, x):
            q, p, y, yp = x
            return [p, 0.5 * (q * q - 1), yp, (q - E) * y]
        if r == 0:
            return v
        s = solve_ivp(rhs, (0, r), [d0, 0, v[0], v[1]], method='DOP853', rtol=1e-12, atol=1e-14)
        return s.y[2:, -1]
    Wr = vm[0] * vp[1] - vm[1] * vp[0]          # W(phi_-, phi_+)
    errs = []
    coef = Fcoef(B)(g3)
    sq = np.sqrt(P7(B, d0))
    for r in np.linspace(0, T, 7):
        a1, b1 = sol(vp, r), sol(vm, r)
        G = -a1[0] * b1[0] / Wr
        p = 12 * 0 + float(o.q(mp.mpf(r))) / 12      # wp(u) = q/12
        Fv = np.polyval(coef, p)
        errs.append((G, Fv / sq))
    ratio = [g / f for g, f in errs]
    say('F4 d0 = %.2f, E = %+.4f (in a gap): G(r,r)/[F(wp;B)/sqrt(P7(B))] at 7 points of a period: %s' % (
        d0, E, ' '.join('%.10f' % x for x in ratio)))


if __name__ == '__main__':
    for d0 in [-0.5, 0.3, 0.7]:
        L = Lattice(d0)
        check_lattice(L)
        Es = check_bands(L)
        tests = [0.5 * (Es[0] + Es[1]), 0.5 * (Es[1] + Es[2]), 0.5 * (Es[3] + Es[4]), Es[6] + 3.0, Es[0] - 0.7]
        for E in tests:
            hermite_halphen(L, E)
        for E in [Es[0] - 0.7, 0.5 * (Es[1] + Es[2]), 0.5 * (Es[3] + Es[4]), 0.5 * (Es[5] + Es[6])]:
            gelfand_dikii(L, E)
    with open(os.path.join(HERE, 'lame_floquet.txt'), 'w') as fh:
        fh.write('# FLOATING POINT (arb Weierstrass functions at 120 bits used as floating values; ODE by scipy DOP853 rtol 1e-12), produced by lame_floquet.py\n')
        fh.write('\n'.join(OUT) + '\n')
