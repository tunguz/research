"""Second part of the independent spectrum check: Kerr comparison, crossings and near-seed shifts.

  1. Kerr throats with the same spins as the two order-one horizons: lowest eigenvalue in the
     claimed sector (Astra: -0.240830975822 and -0.243311196531, both above -1/4).
  2. Sign changes of lambda + 1/4 quoted in research/spectrum/README.md section 3.
  3. The eigenvalue that vanishes at a bifurcation seed, followed onto the non-Kerr branch and onto
     the Kerr throat with the same two spins. research/spectrum/transverse_shift.py gives
        n = 0 (G'(0) = a tau):  branch (910 a/5973 - 1033847/205459254) tau^2,
                                Kerr   (1003/1135134 - 910 a/5973) tau^2,
        n = 1 (even):           branch +(4050/2887027) tau,   Kerr -(4050/2887027) tau.

Run:  python3 shift_check.py     (after bf_check.py; same requirements)
"""
import functools
import sys

import mpmath as mp
import numpy as np

import bf_check as B
import dr_operator

print = functools.partial(print, flush=True)


def order_zero(s, tau, a, G=None):
    mid = s.mid
    m0 = mp.mpf(3)/14
    tau, a = mp.mpf(tau), mp.mpf(a)
    if G is None:
        G = m0 + tau*(a*s.x + m0*s.x**3/6)

    def cons(G):
        r1 = s.D1[mid, :]
        r2 = s.D3[mid, :].copy()
        r2[mid] = r2[mid] - tau
        return np.array([r1.dot(G) - a*tau, r2.dot(G)], dtype=object), np.vstack([r1, r2])
    return B.newton(s, G, cons)


def kerr_match(s, jm, jp, m0, z0):
    """Affine G = m + z x (Kerr) with prescribed spins; spins from the same quadrature as the branch."""
    Int = B.integrator(s)

    def spins(m, z):
        G = m + z*s.x
        d = s.diagnostics(G)
        K = d['K'][s.mid]
        P, Q1 = d['P'], d['Q1']
        om = Int.dot(mp.sqrt(K)/(G*P**2))
        lm = 2*G[-1]*mp.sqrt(P[-1])/abs(Q1[-1])
        lp = 2*G[0]*mp.sqrt(P[0])/abs(Q1[0])
        a = lm*lp*om[0]/2
        return a*lm*Int.dot(P*om/G)[0]/4, a*lp*Int.dot(P*(om[0]-om)/G)[0]/4, a

    def f(m, z):
        u, v, _ = spins(m, z)
        return u - jm, v - jp
    m, z = mp.findroot(f, (m0, z0))
    return m, z, spins(m, z)[2]


def nearest_zero(sec, bg, info, deg=20):
    ev, herm, _ = sec.spectrum(bg, info, 0, 0, deg, k=12)
    return ev[np.argmin(np.abs(ev))], ev[0]


def main():
    mp.mp.dps = 40
    N = 40
    fn, _ = dr_operator.coefficient_matrices()
    sec = B.Sector(fn, nq=200)
    t = sec.t
    s = B.Solver(N)

    print('=== 1. Kerr throats with the same spins ===')
    saved = {}
    for tau, sector, quoted in ((-6, (0, 0), -0.240830975822), (4, (2, -2), -0.243311196531)):
        G = B.order_one(s, tau)
        saved[tau] = G
        bg, info = B.grid_data(s, G, t)
        mk = B.kerr_same_spin(info['jm'])
        bgk, infok = B.seed_bg(mk, t)
        evk, _, _ = sec.spectrum(bgk, infok, sector[0], sector[1], 24, k=2)
        print('tau = %+d: Kerr m = %.14f  X = %.10f  relative area change = %+.4f ppm'
              % (tau, mk, mk/(1-3*mk), 1e6*(info['area']/infok['area'] - 1)))
        print('          Kerr lowest eigenvalue in sector %s: %.12f   (quoted %.12f)   (B.58, kappa = 2: %.12f)'
              % (sector, evk[0], quoted, B.dr_block(2, mk/(1-3*mk))[0]))

    print('\n=== 2. quoted sign changes of lambda + 1/4 on the even order-one family ===')
    for sector, lo, hi in (((0, 0), '-5.63182', '-5.63180'), ((2, -2), '3.61866', '3.61868')):
        vals = []
        for tv in (lo, hi):
            start = saved[-6] if tv.startswith('-') else saved[4]
            G = B.order_one(s, mp.mpf(tv), G=start)
            bg, info = B.grid_data(s, G, t)
            ev, _, _ = sec.spectrum(bg, info, sector[0], sector[1], 24, k=2)
            vals.append(ev[0] + 0.25)
        root = float(lo) - vals[0]*(float(hi) - float(lo))/(vals[1] - vals[0])
        print('sector %-7s tau = %s: %+.3e   tau = %s: %+.3e   linear interpolation %.6f'
              % (sector, lo, vals[0], hi, vals[1], root))

    print('\n=== 3. the eigenvalue that vanishes at the seed ===')
    print('n = 0 family, G\'(0) = a tau, G\'\'\'(0) = tau G(0)')
    for a in ('0', '0.01'):
        af = float(a)
        pb = 910*af/5973 - 1033847/205459254
        pk = 1003/1135134 - 910*af/5973
        for tau in ('0.1', '0.05'):
            tf = float(tau)
            G = order_zero(s, tau, a)
            bg, info = B.grid_data(s, G, t)
            lam, _ = nearest_zero(sec, bg, info)
            m, z, ak = kerr_match(s, mp.mpf(info['jm']), mp.mpf(info['jp']), mp.mpf(3)/14, (mp.mpf(a) + mp.mpf(3)/140)*mp.mpf(tau))
            Gk = m + z*s.x
            bgk, infok = B.grid_data(s, Gk, t)
            lamk, _ = nearest_zero(sec, bgk, infok)
            print('  a = %-5s tau = %-5s branch %+.6e (predicted %+.6e)   Kerr %+.6e (predicted %+.6e)   area ratio - 1 = %+.4e tau^4'
                  % (a, tau, lam/tf**2, pb, lamk/tf**2, pk, (info['area']/infok['area'] - 1)/tf**4))
    print('n = 1 even family, G\'\'\'\'(0) = tau G(0)')
    c1 = 4050/2887027
    for tau in ('0.2', '-0.2'):
        tf = float(tau)
        G = B.order_one(s, mp.mpf(tau))
        bg, info = B.grid_data(s, G, t)
        lam, _ = nearest_zero(sec, bg, info)
        mk = B.kerr_same_spin(info['jm'])
        bgk, infok = B.seed_bg(mk, t)
        lamk, _ = nearest_zero(sec, bgk, infok)
        print('  tau = %-5s branch %+.6e (predicted %+.6e)   Kerr %+.6e (predicted %+.6e)'
              % (tau, lam/tf, c1, lamk/tf, -c1))


if __name__ == '__main__':
    main()
