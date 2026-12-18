"""Independent spot-check of research/spectrum/zero_sign and of where the Kerr growing mode sits.

Uses my own background solver and my own Durkee-Reall operator from the third review
(../independent-2026-12-14-perturbations). Nothing here imports Astra's code.

  1. Durkee-Reall (B.58) at X = 7/5: lowest eigenvalue for kappa = 2, 3, 4. The growing mode that
     research/exterior/kerr_evans proves is in the kappa = 2 sector with zero fibre charge.
  2. Order-zero family, G'(0) = a tau, G'''(0) = tau G(0): the small eigenvalue lambda_2 on the
     non-affine horizon N, on its second non-affine partner and on the Kerr throat K with the same
     two spins, and the area ratios, at the points quoted in zero_sign/README.md.

Run:  python3 -B zero_sign_check.py
"""
import functools
import pathlib
import sys

import mpmath as mp
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'independent-2026-12-14-perturbations'))
import bf_check as B  # noqa: E402
import dr_operator  # noqa: E402
import shift_check as S  # noqa: E402

print = functools.partial(print, flush=True)


def branch(s, tau, a, cache):
    """Continuation in tau at fixed a, in steps of at most 0.25."""
    tau, a = mp.mpf(tau), mp.mpf(a)
    G, t = None, mp.mpf(0)
    key = None
    for (t0, a0), G0 in cache.items():
        if a0 == a and t0 <= tau and (key is None or t0 > key[0]):
            key = (t0, a0)
    if key is not None:
        t, G = key[0], cache[key]
    while t < tau:
        t = min(tau, t + mp.mpf('0.25'))
        G = S.order_zero(s, t, a, G=G)
        cache[(t, a)] = G
    return G


def kerr_guess(tau, a):
    tau, a = mp.mpf(tau), mp.mpf(a)
    b = mp.mpf(213076)/7825545
    z = (a + mp.mpf(3)/140)*tau
    m = mp.mpf(3)/14 - mp.mpf(7)/45*z**2 + mp.mpf(13)/550*tau*(z - b*tau)
    return m, z


def measure(s, sec, G, deg=24):
    bg, info = B.grid_data(s, G, sec.t)
    ev, herm, _ = sec.spectrum(bg, info, 0, 0, deg, k=4)
    return ev, info


def main():
    mp.mp.dps = 40
    print('=== 1. (B.58) at X = 7/5, zero fibre charge ===')
    for kappa in (2, 3, 4):
        ev = B.dr_block(kappa, 1.4)
        print('  kappa = %d: eigenvalues/(4+12X) = %s' % (kappa, np.array2string(ev, precision=6)))
    lo = [(x, B.dr_block(2, x)[0]) for x in np.linspace(0.3, 3.0, 2701)]
    below = [x for x, v in lo if v < -0.25]
    print('  kappa = 2 lowest eigenvalue is below -1/4 for %.4f < X < %.4f only; at X = 1.4 it is %.6f'
          % (below[0], below[-1], B.dr_block(2, 1.4)[0]))

    fn, _ = dr_operator.coefficient_matrices()
    sec = B.Sector(fn, nq=200)
    s = B.Solver(40)
    cache = {}

    print('\n=== 2. order-zero family: small eigenvalue and area at equal spins ===')
    rows = [('1', '0.04', 'N: +0.001222173, K: -0.005459561, area -2.40714e-06'),
            ('1.28881235', '0.02618261', 'partner: -0.001555331, area -2.32337e-06'),
            ('2.5', '0.03', 'N: l2 +0.00150113, l1 -0.25047815, K: -0.02979418'),
            ('1', '0.00573853', 'a_K at tau = 1: Kerr l2 = 0'),
            ('1', '0.01913928', 'a_A at tau = 1: equal area'),
            ('1', '0.03240867', 'a_N at tau = 1: N l2 = 0, l1 = -0.24831647'),
            ('2.420347416', '0.02913037217', 'both l2(N) = 0 and l1(N) = -1/4')]
    spins = {}
    for tau, a, quoted in rows:
        G = branch(s, tau, a, cache)
        ev, info = measure(s, sec, G)
        ev20, _ = measure(s, sec, G, deg=18)
        m0, z0 = kerr_guess(tau, a)
        m, z, ak = S.kerr_match(s, mp.mpf(info['jm']), mp.mpf(info['jp']), m0, z0)
        evk, infok = measure(s, sec, m + z*s.x)
        spins[(tau, a)] = (info['jm'], info['jp'], info['area'])
        print('tau = %-12s a = %-14s residual %.1e' % (tau, a, info['maxE']))
        print('   N:    lambda_1 = %+.9f   lambda_2 = %+.9f   (degree 18: %+.9f, %+.9f)'
              % (ev[0], ev[1], ev20[0], ev20[1]))
        print('   Kerr: lambda_1 = %+.9f   lambda_2 = %+.9f   m = %.10f  z = %+.10f'
              % (evk[0], evk[1], float(m), float(z)))
        print('   area(N)/area(Kerr) - 1 = %+.5e      quoted: %s' % (info['area']/infok['area'] - 1, quoted))
    p, q = spins[('1', '0.04')], spins[('1.28881235', '0.02618261')]
    print('\nSame spins? selected (%.10f, %.10f)  partner (%.10f, %.10f)  relative differences %.1e, %.1e'
          % (p[0], p[1], q[0], q[1], abs(p[0]/q[0] - 1), abs(p[1]/q[1] - 1)))
    print('area(partner)/area(selected) - 1 = %+.5e   (quoted difference of the two ratios: %+.5e)'
          % (q[2]/p[2] - 1, -2.32337e-6 + 2.40714e-6))


if __name__ == '__main__':
    main()
