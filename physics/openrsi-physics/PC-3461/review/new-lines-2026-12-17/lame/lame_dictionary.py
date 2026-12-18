"""FLOATING POINT checks of the elliptic dictionary (lame_core.py) for the limit of
BOUNDED_DEFICIT.md section 3, and comparison with the CERTIFIED grid table of the limit study.

Part A: closed forms vs direct ODE integration (scipy DOP853, rtol 1e-13) for several d0:
        q, q', J = int q, Y = dq/dd0, Y', int Y on [0, 2 R0]; the half period R0 against the
        turning time and against the integral formula of BOUNDED_DEFICIT (24); s_m; the
        secular (Picard-Fuchs) relation R0'(d0) = -R0 (qbar + c3/2)/Nd; the d0-derivative of the
        closed form against the ODE field Y.
Part B: the Kerr vertex in elliptic form (m_v = 2 zeta/(1+zeta), rho_K = log(1 - m_v),
        d_max = (2 m_v - 1)/sqrt(1 - m_v + m_v^2) = (3 zeta - 1)/sqrt(1 + 3 zeta^2), e = 2 K^2 m_v/pi^2,
        tau = (15/4)(2K/pi)^4 (1 - m_v + m_v^2)), and the symmetric point (d_min, h_0, dH/dd0),
        all at 30 digits, against the certified enclosures of limit_cert_table.txt.
Run:  python -B lame_dictionary.py [path to limit_cert_table.txt]   (writes lame_dictionary.txt here)
"""
import os
import re
import sys

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lame_core import Orbit, T_zeta, vertex_from_tau, d0_of_m, m_of_d0  # noqa: E402

mp.mp.dps = 30
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    OUT.append(s)


def ode(d0, rend):
    def rhs(r, v):
        q, p, Y, Yp, J, IY = v
        return [p, 0.5 * (q * q - 1), Yp, q * Y, q, Y]
    return solve_ivp(rhs, (0, rend), [d0, 0, 1, 0, 0, 0], method='DOP853', rtol=1e-13, atol=1e-15,
                     dense_output=True)


def partA():
    say('# Part A: closed forms against the ODE (max abs error on 400 points of [0, 2 R0])')
    say('# d0 | m | R0 closed | R0 turning time (ODE) | R0 BOUNDED_DEFICIT integral | err q | err q\' | err J | err Y | err Y\' | err intY | secular rel. | dR0/dd0 FD vs formula')
    for d0 in [-0.95, -0.7, -0.3, 0.0, 0.3, 0.6, 0.85, 0.94]:
        o = Orbit(d0)
        R0 = float(o.R0)
        sol = ode(d0, 2 * R0 + 0.01)
        rr = np.linspace(1e-6, 2 * R0, 400)
        V = sol.sol(rr)
        e = np.zeros(6)
        for i, r in enumerate(rr):
            rm = mp.mpf(r)
            cf = [o.q(rm), o.qp(rm), o.J(rm), o.Y(rm), o.Yp(rm), o.intY(rm)]
            idx = [0, 1, 4, 2, 3, 5]          # ODE state: q p Y Yp J IY
            e = np.maximum(e, [abs(float(cf[k]) - V[idx[k], i]) for k in range(6)])
        # turning time: first r > 0 with q' = 0 (sign change from negative)
        def ev(r, v):
            return v[1]
        ev.direction = 1
        ev.terminal = True
        s2 = solve_ivp(lambda r, v: [v[1], 0.5 * (v[0] ** 2 - 1)], (0, 60), [d0, 0], method='DOP853',
                       rtol=1e-13, atol=1e-15, events=ev)
        Rturn = s2.t_events[0][0]
        # BOUNDED_DEFICIT (24) integral: v = q + 1, P(v) = v sqrt(1 - v/3), g = P^-1 on (-1, 2),
        # D0 = P(1 + d0), R0 = int_0^1 [g'(D0 y) + g'(-D0 y)] / sqrt(1 - y^2) dy,  g'(w) = 1/P'(g(w))
        P = lambda v: v * mp.sqrt(1 - v / 3)
        dP = lambda v: mp.sqrt(1 - v / 3) - v / (6 * mp.sqrt(1 - v / 3))
        D0 = P(1 + o.d0)

        def g(w):
            return mp.findroot(lambda v: P(v) - w, (mp.mpf(-1) + mp.mpf('1e-20'), mp.mpf(2) - mp.mpf('1e-20')),
                               solver='bisect' if False else 'anderson')
        gp = lambda w: 1 / dP(g(w))
        Rint = mp.quad(lambda th: gp(D0 * mp.sin(th)) + gp(-D0 * mp.sin(th)), [0, mp.pi / 2])
        # secular relation: Y(r + 2R0) - Y(r) = -2 R0'(d0) q'(r); formula R0' = -R0 (qbar + c3/2)/Nd
        r1 = mp.mpf('0.37')
        lhs = (o.Y(r1 + 2 * o.R0) - o.Y(r1)) / (-2 * o.qp(r1))
        rhs = -o.R0 * (o.qbar + o.c3 / 2) / o.Nd
        h = mp.mpf('1e-12')
        fd = (Orbit(o.d0 + h).R0 - Orbit(o.d0 - h).R0) / (2 * h)
        say('%.2f | %.12f | %.15f | %.13f | %.15f | %.1e | %.1e | %.1e | %.1e | %.1e | %.1e | %.2e | %.2e' % (
            d0, o.m, R0, Rturn, Rint, *e, abs(lhs - rhs), abs(fd - rhs)))
    # s_m: time to q = -1, integral formula of BOUNDED_DEFICIT section 3 vs closed form
    say('# s_m (time from the top to q = -1): BOUNDED_DEFICIT integral vs closed form (cd^2(lam s_m) = (1+m-N)/(3m))')
    for d0 in [-0.7, 0.0, 0.6]:
        o = Orbit(d0)
        smi = mp.quad(lambda y: 1 / mp.sqrt((1 - y) * (1 + y - (1 + o.d0) * (1 + y + y * y) / 3)), [0, 1])
        target = (1 + o.m - o.N) / (3 * o.m)          # cd^2 at q = -1
        # cd(x)^2 = target, x in (0, K): sn(x + K)^2 = target -> x = F(asin sqrt(target)) - K, reflected
        x = o.K - mp.ellipf(mp.asin(mp.sqrt(target)), o.m)
        smc = x / o.lam
        say('d0 = %.2f  s_m integral %.20f  closed %.20f  diff %.1e' % (d0, smi, smc, abs(smi - smc)))


def parse_table(path):
    rows = {}
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        f = [x.strip() for x in line.split('|')]
        tau = f[0]
        nums = lambda s: [mp.mpf(v) for v in re.findall(r'[-+]?\d*\.?\d+(?:e[-+]?\d+)?', s)]
        dmin = nums(f[2])
        dmax = nums(f[3])
        rhoK = nums(f[6])
        h0 = nums(f[7])
        dtde = nums(f[8])
        Hd = nums(f[9])
        rows[tau] = dict(dmin=dmin, dmax=dmax, rhoK=rhoK, h0=h0, dtde=dtde, Hd=Hd)
    return rows


def inside(v, ball, midrad=True):
    """v (30 digits) in the printed arb ball [mid +- rad] (midrad) or in the interval [lo, hi]."""
    if midrad:
        return abs(v - ball[0]) <= ball[1]
    return ball[0] <= v <= ball[1]


def partB(table):
    say('')
    say('# Part B: grid constants from the closed forms (30 digits) against limit_cert_table.txt')
    say('# tau | m_vertex | d_max closed | in cert? | rho_K closed | in? | dtau/de closed | in? | d_min closed | in? | h0 = h(d_min,0) closed | in? | h(d_min+1e-10) | in? | dH/dd0 sym closed | in? | (3 zeta-1)/sqrt(1+3 zeta^2) - d_max ; tau(T_zeta) - tau')
    allok = True
    h0ok = True
    for tau, row in table.items():
        omega = (4 * mp.mpf(tau) / 15) ** mp.mpf('0.25')
        goal = mp.pi * omega
        v = vertex_from_tau(tau)
        m = v['m']
        # d_max from R0 (closed form) = pi omega, independently of the vertex formula
        f = lambda d: Orbit(d).R0 - goal
        dmax = mp.findroot(f, (mp.mpf(v['dmax']) - mp.mpf('1e-6'), mp.mpf(v['dmax']) + mp.mpf('1e-6')),
                           solver='anderson')
        z = v['zeta']
        chk = (3 * z - 1) / mp.sqrt(1 + 3 * z * z) - dmax
        # tau from T_zeta directly
        tz = mp.mpf(15) / 4 * (T_zeta(z) / mp.pi) ** 4 * (1 + 3 * z * z) - mp.mpf(tau)
        # d_min: H(d0, 0) = 2 s(0) = pi omega
        g = lambda d: 2 * Orbit(d).s_of_t(0) - goal
        a, b = mp.mpf(row['dmin'][0]) - mp.mpf('1e-8'), mp.mpf(row['dmin'][1]) + mp.mpf('1e-8')
        dmin = mp.findroot(g, (a, b), solver='anderson')
        o = Orbit(dmin)
        area = o.area(0)
        h0 = mp.sqrt(mp.pi * omega ** 5 * (1 - dmin ** 2) / (8 * area))
        # limit_cert.py evaluates the symmetric-point data at the upper bracket point
        # d = d_min(float) + 1e-10 with omega = H/pi there; reproduce that value too (the printed d_min
        # interval is rounded to 12 decimals, so this comparison allows a slack of 1e-11)
        dof = row['dmin'][1]
        oo = Orbit(dof)
        om2 = 2 * oo.s_of_t(0) / mp.pi
        h_off = mp.sqrt(mp.pi * om2 ** 5 * (1 - dof ** 2) / (8 * oo.area(0)))
        hh = mp.mpf('1e-10')
        Hd = (2 * Orbit(dmin + hh).s_of_t(0) - 2 * Orbit(dmin - hh).s_of_t(0)) / (2 * hh)
        checks = [inside(dmax, row['dmax'], False), inside(v['rhoK'], row['rhoK']),
                  inside(v['dtau_de'], row['dtde']), inside(dmin, row['dmin'], False),
                  inside(h0, row['h0']), abs(h_off - row['h0'][0]) <= row['h0'][1] + mp.mpf('1e-11'), inside(Hd, row['Hd'])]
        allok &= all(checks[:4]) and checks[5] and checks[6]
        h0ok &= checks[4]
        say('%s | %.15f | %.13f | %s | %.13f | %s | %.6f | %s | %.12f | %s | %.12f | %s | %.12f | %s | %.8f | %s | %.1e, tau(T_zeta) err %.1e' % (
            tau, m, dmax, checks[0], v['rhoK'], checks[1], v['dtau_de'], checks[2], dmin, checks[3], h0, checks[4],
            h_off, checks[5], Hd, checks[6], abs(chk), abs(tz)))
    say('# d_max, rho_K, dtau/de, d_min, h(offset point), dH/dd0 inside the certified enclosures at all %d levels: %s' % (len(table), allok))
    say('# exact h_0 = h(d_min, 0) inside the printed h0 enclosure at all levels: %s '
        '(the table column is h at d_min + 1e-10, see README)' % h0ok)


if __name__ == '__main__':
    tab = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', '..', 'depth-program-2026-12-17', 'limit',
                                                              'limit_cert_table.txt')
    partA()
    partB(parse_table(tab))
    with open(os.path.join(HERE, 'lame_dictionary.txt'), 'w') as fh:
        fh.write('# FLOATING POINT (mpmath 30 digits; ODE by scipy DOP853 rtol 1e-13), produced by lame_dictionary.py\n')
        fh.write('\n'.join(OUT) + '\n')
