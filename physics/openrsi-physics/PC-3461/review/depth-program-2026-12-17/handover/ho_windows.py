"""Upper-part windows: K_h(n) and tau_n(K_h(n)) for several hand-over depths eps_h (exact formulas).

eps_n(K) = exp(-(n+1) pi gamma/omega), gamma = sqrt(3m-1), omega = sqrt(25-35m)/2 at the upper root m of
8 m^3 (1-m)^2 (1-2m) = K. The upper part of order n at hand-over depth eps_h is K in [K_h(n), M_n] with
eps_n(K_h(n)) = eps_h; tau_n(K) = b_n^-2 log(K_*/K). The limit n -> oo of tau_n(K_h(n)) is
(15/4) (log(1/eps_h)/pi)^4. Values are computed with mpmath at 30 digits (floating point, but the
monotone root-finding makes them reliable to the digits printed).

Run:  python3 ho_windows.py [OUT]
"""
import pathlib
import sys

import mpmath as mp

mp.mp.dps = 30
KSTAR = mp.mpf(32)/729


def K_of_m(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def eps(n, m):
    g = mp.sqrt(3*m - 1)
    o = mp.sqrt(25 - 35*m)/2
    return mp.e**(-(n + 1)*mp.pi*g/o)


def Kh(n, eh):
    # eps_n increases with K (m decreases towards 1/3); solve in m on (1/3, 1/2)
    f = lambda m: mp.log(eps(n, m)) - mp.log(eh)
    m = mp.findroot(f, (mp.mpf(1)/3 + mp.mpf('1e-12'), mp.mpf('0.4999')), solver='bisect')
    return K_of_m(m)


def bn(n):
    l = n + 3
    return mp.mpf(10)/(3*l*(l + 1) - 8)


def Kn(n):
    m = (1 - bn(n))/3
    return K_of_m(m)


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else None
    ehs = [mp.mpf('1e-2'), mp.mpf('5e-3'), mp.mpf('3e-3'), mp.mpf('2e-3')]
    lines = ['# n  K_n  eps_n(K_n)  |  for eps_h = 1e-2, 5e-3, 3e-3, 2e-3: K_h(n) tau_n(K_h(n))']
    for n in list(range(4, 21)) + [25, 30, 40, 60, 100]:
        row = '%3d %.8f %.4f |' % (n, Kn(n), eps(n, (1 - bn(n))/3 + 0) if False else
                                   eps(n, mp.findroot(lambda m: K_of_m(m) - Kn(n), (mp.mpf(1)/3 + mp.mpf('1e-15'), mp.mpf('0.4999')), solver='bisect')))
        for eh in ehs:
            k = Kh(n, eh)
            row += '  %.6f %7.2f' % (k, mp.log(KSTAR/k)/bn(n)**2)
        lines.append(row)
    lines.append('limit n->oo tau_h = (15/4)(log(1/eps_h)/pi)^4: ' +
                 ', '.join('%.1f' % (mp.mpf(15)/4*(mp.log(1/eh)/mp.pi)**4) for eh in ehs))
    txt = '\n'.join(lines) + '\n'
    print(txt)
    if out:
        (out / 'ho_windows.txt').write_text(txt)


if __name__ == '__main__':
    main()
