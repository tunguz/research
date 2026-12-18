"""CERTIFIED (python-flint arb, 128 bits): the grid constants d_min, d_max, h_0, rho_K and dtau/de of the
limit study recomputed from the closed forms, without any ODE integration.

Closed forms (README section 2): with m = 1/2 + 3 d0/(2 sqrt(12 - 3 d0^2)), N = sqrt(1 - m + m^2),
lam = 1/(2 sqrt N), w1 = K(m)/lam = R0, w3 = i K(1-m)/lam, and the Weierstrass functions of the lattice
2 w1 Z + 2 w3 Z (arb's lattice Z + tau Z, tau = w3/w1, rescaled by 2 w1):
    q(r) = 12 wp(r + w1 + w3),   J(r) = int_0^r q = -12 [zeta(r + w1 + w3) - zeta(w1 + w3)],
    q'(r) = -sqrt(q^3/3 - q + d0 - d0^3/3)   for 0 < r < R0 (q decreases on the first half period),
    Y(r) = [q'(J + c3 r/2) - 2 q^2 + c3 q + 4] / Nd,   c3 = d0 (d0^2 - 3),  Nd = (1 - d0^2)(4 - d0^2),
    int_0^s Y = [q(s)(J(s) + c3 s/2) + c3 J(s)/2 - 6 q'(s) + s] / Nd.
Logic (WRITTEN ARGUMENT, from BOUNDED_DEFICIT (22), (24)):
  * on (0, R0) the sign of Y is the sign of F0 = Y/(-q'), which decreases strictly from +inf to -inf;
    so for 0 < r < R0:  Y(r) > 0  iff  r < s0(d0)  (s0 = first zero of Y);
  * H(d0, 0) = 2 s0(d0) and R0(d0) are strictly increasing in d0.
  Hence d_min lies in (a, b) if  pi omega/2 < R0(a), Y(pi omega/2; a) < 0  and  Y(pi omega/2; b) > 0,
  and d_max lies in (a, b) if  R0(a) < pi omega < R0(b).  At d_min, s0 = pi omega/2 exactly, so
  h_0^2 = pi omega^5 (1 - d_min^2) / (16 int_0^{pi omega/2} Y), evaluated with d0 = the ball (a, b).
  The vertex: m_v = m(d_max), rho_K = log(1 - m_v), e = 2 K^2 m_v/pi^2,
  tau = (15/4)(2K/pi)^4 (1 - m_v + m_v^2), dtau/de from dK/dm = (E - (1-m)K)/(2m(1-m)).
Brackets are placed with the floating values of lame_dictionary.py (d_min, d_max +- 1e-12).
Run: python -B lame_arb.py [limit_cert_table.txt]   (writes lame_arb.txt here; seconds)
"""
import os
import re
import sys

import mpmath as mp
from flint import acb, arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lame_core import Orbit, vertex_from_tau  # noqa: E402

ctx.prec = 128
mp.mp.dps = 30
PI = arb.pi()
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    OUT.append(s)


class ArbOrbit:
    def __init__(self, d0):
        d0 = arb(d0)
        self.d0 = d0
        m = arb(1) / 2 + 3 * d0 / (2 * (12 - 3 * d0 * d0).sqrt())
        self.m = m
        N = (1 - m + m * m).sqrt()
        lam = 1 / (2 * N.sqrt())
        K = acb(m).elliptic_k().real
        Kp = acb(1 - m).elliptic_k().real
        self.K, self.lam = K, lam
        self.R0 = K / lam
        self.w1 = acb(self.R0)
        self.w3 = acb(0, Kp / lam)
        self.s = 2 * self.w1
        self.tau = self.w3 / self.w1
        self.w2 = self.w1 + self.w3
        self.zw2 = self.zeta(self.w2)
        self.c3 = d0 * (d0 * d0 - 3)
        self.Nd = (1 - d0 * d0) * (4 - d0 * d0)

    def wp(self, u):
        return (u / self.s).elliptic_p(self.tau) / self.s ** 2

    def zeta(self, u):
        return (u / self.s).elliptic_zeta(self.tau) / self.s

    def parts(self, r):
        """q, q', J at real r in (0, R0) (arb balls)."""
        u = acb(r) + self.w2
        q = (12 * self.wp(u)).real
        J = (-12 * (self.zeta(u) - self.zw2)).real
        d0 = self.d0
        rad = q ** 3 / 3 - q + d0 - d0 ** 3 / 3
        qp = -rad.sqrt()
        return q, qp, J

    def Y(self, r):
        q, qp, J = self.parts(r)
        return (qp * (J + self.c3 * r / 2) - 2 * q * q + self.c3 * q + 4) / self.Nd

    def intY(self, s):
        q, qp, J = self.parts(s)
        return (q * (J + self.c3 * s / 2) + self.c3 * J / 2 - 6 * qp + s) / self.Nd


def vertex_arb(m):
    K = acb(m).elliptic_k().real
    E = acb(m).elliptic_e().real
    dK = (E - (1 - m) * K) / (2 * m * (1 - m))
    tau = arb(15) / 4 * (2 * K / PI) ** 4 * (1 - m + m * m)
    dtau = arb(15) / 4 * (4 * (2 / PI) ** 4 * K ** 3 * dK * (1 - m + m * m) + (2 * K / PI) ** 4 * (2 * m - 1))
    de = 2 / PI ** 2 * (2 * K * dK * m + K * K)
    return tau, (1 - m).log(), dtau / de


def parse(path):
    rows = {}
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.split('|')]
        nums = lambda s: re.findall(r'[-+]?\d*\.?\d+(?:e[-+]?\d+)?', s)
        rows[f[0]] = dict(dmin=nums(f[2]), dmax=nums(f[3]), rhoK=nums(f[6]), h0=nums(f[7]), dtde=nums(f[8]))
    return rows


def ball(mid, rad):
    return arb(mid, rad)


def main(path):
    tab = parse(path)
    say('# CERTIFIED (arb 128 bits, closed forms; logic of the header).  For each level: the certified bracket of d_min')
    say('# and d_max (width 2e-12), h_0 = h(d_min, 0), rho_K and dtau/de at the vertex; then whether each certified')
    say('# ball meets the corresponding certified ball of limit_cert_table.txt (the h0 column there is h at d_min + 1e-10).')
    say('# tau | d_min in | d_max in | h_0 | rho_K | dtau/de | overlap with table: d_min d_max rho_K dtau/de h0')
    allok = True
    for tau_s, row in tab.items():
        tau = arb(tau_s)
        omega = (4 * tau / 15) ** arb('0.25')
        half = PI * omega / 2
        # floating guides
        om = (4 * mp.mpf(tau_s) / 15) ** mp.mpf('0.25')
        dmin_f = mp.findroot(lambda d: 2 * Orbit(d).s_of_t(0) - mp.pi * om,
                             (mp.mpf(row['dmin'][0]), mp.mpf(row['dmin'][1])), solver='anderson')
        v = vertex_from_tau(tau_s)
        dmax_f = v['dmax']
        eps = mp.mpf('1e-12')
        a, b = arb(mp.nstr(dmin_f - eps, 25)), arb(mp.nstr(dmin_f + eps, 25))
        oa, ob = ArbOrbit(a), ArbOrbit(b)
        ok_min = (half < oa.R0) and (oa.Y(half) < 0) and (ob.Y(half) > 0)
        ca, cb = arb(mp.nstr(dmax_f - eps, 25)), arb(mp.nstr(dmax_f + eps, 25))
        ok_max = (ArbOrbit(ca).R0 < 2 * half) and (ArbOrbit(cb).R0 > 2 * half)
        Dmin = a.union(b)
        oD = ArbOrbit(Dmin)
        h0 = (PI * omega ** 5 * (1 - Dmin * Dmin) / (16 * oD.intY(half))).sqrt()
        Dmax = ca.union(cb)
        mv = ArbOrbit(Dmax).m
        tau_v, rhoK, dtde = vertex_arb(mv)
        ok_tau = tau_v.overlaps(tau)
        # comparisons with the table
        tmin = arb(row['dmin'][0]).union(arb(row['dmin'][1]))
        tmax = arb(row['dmax'][0]).union(arb(row['dmax'][1]))
        trho = ball(row['rhoK'][0], row['rhoK'][1])
        tdt = ball(row['dtde'][0], row['dtde'][1])
        th0 = ball(row['h0'][0], row['h0'][1])
        ov = [Dmin.overlaps(tmin), Dmax.overlaps(tmax), rhoK.overlaps(trho), dtde.overlaps(tdt), h0.overlaps(th0)]
        allok &= ok_min and ok_max and ok_tau and all(ov[:4])
        say('%s | %s | %s | %s | %s | %s | %s %s %s %s %s | brackets certified: %s %s, vertex level encloses tau: %s' % (
            tau_s, Dmin.str(13), Dmax.str(13), h0.str(12, radius=True), rhoK.str(13, radius=True),
            dtde.str(8, radius=True), *ov, ok_min, ok_max, ok_tau))
    say('# all brackets certified, vertex levels enclose tau, and d_min, d_max, rho_K, dtau/de meet the table: %s' % allok)


if __name__ == '__main__':
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'depth-program-2026-12-17', 'limit',
                                                               'limit_cert_table.txt')
    main(path)
    with open(os.path.join(HERE, 'lame_arb.txt'), 'w') as fh:
        fh.write('# produced by lame_arb.py\n' + '\n'.join(OUT) + '\n')
