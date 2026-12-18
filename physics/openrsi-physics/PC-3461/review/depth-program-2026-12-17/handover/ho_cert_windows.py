"""CERTIFIED (ball arithmetic, python-flint/arb): the hand-over levels K_h(n) of the upper parts.

For each order n and hand-over depth eps_h this encloses the unique level K_h(n) at which
    eps_n(K) = exp(-(n+1) pi gamma/omega) = eps_h,   gamma = sqrt(3m-1), omega = sqrt(25-35m)/2,
    K = 8 m^3 (1-m)^2 (1-2m), m the upper root in (1/3, 1/2).
Method: on m in (1/3, 1/2) both K(m) and eps_n(m) are strictly decreasing (K' = 8m^2(1-m)(3m-1)(4m-3) < 0 there,
checked below by interval evaluation of this factored form; gamma/omega is increasing in m because
gamma increases and omega decreases). Bisection on m with rigorous sign tests of eps_n(m) - eps_h at
exact dyadic points gives [m_lo, m_hi] containing the root; then K_h is enclosed by [K(m_hi), K(m_lo)].
Also encloses tau_n(K_h) = b_n^-2 log(K_*/K_h) and the depth at the Kerr resonance, eps_n(K_n).
All arithmetic is arb with outward rounding; inputs eps_h are exact decimals.

Run:  python3 ho_cert_windows.py [OUT]
"""
import pathlib
import sys

from flint import arb, ctx

ctx.prec = 160
KSTAR = arb(32)/729


def K_of(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def dK(m):
    # derivative of 8 m^3 (1-m)^2 (1-2m), factored: 8 m^2 (1-m)(3m-1)(4m-3)
    return 8*m**2*(1 - m)*(3*m - 1)*(4*m - 3)


def eps_of(n, m):
    g = (3*m - 1).sqrt()
    o = (25 - 35*m).sqrt()/2
    return (-(n + 1)*arb.pi()*g/o).exp()


def bracket(n, eh, lo=None, hi=None):
    lo = arb(1)/3 + arb(2)**-20 if lo is None else lo
    hi = arb('0.49') if hi is None else hi
    assert eps_of(n, lo) > eh and eps_of(n, hi) < eh
    for _ in range(120):
        mid = arb((lo + hi).mid()/2)            # exact midpoint (a dyadic number)
        e = eps_of(n, mid)
        if e > eh:
            lo = mid
        elif e < eh:
            hi = mid
        else:
            break
    return lo, hi


def Kn(n):
    l = n + 3
    b = arb(10)/(3*l*(l + 1) - 8)
    return K_of((1 - b)/3), b


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else None
    # monotonicity of K on the upper-root range used: K' < 0 on [1/3 + 2^-40, 0.49]
    whole = arb(1)/3 + arb(2)**-20
    whole = whole.union(arb('0.49'))
    # interval evaluation over the whole bracket is too crude; subdivide
    pts = 256
    a0 = arb(1)/3 + arb(2)**-20
    step = (arb('0.49') - a0)/pts
    ok = True
    for i in range(pts):
        I = (a0 + i*step).union(a0 + (i + 1)*step)
        # sign of K' = 8 m^2 (1-m)(3m-1)(4m-3), factor by factor (avoids ball overestimation)
        if not (I > 0 and (1 - I) > 0 and (3*I - 1) > 0 and (4*I - 3) < 0):
            ok = False
    lines = ['# CERTIFIED (arb, prec 160): K strictly decreasing on (1/3+2^-20, 0.49]: %s' % ok,
             '# n | eps_n at K_n (Kerr resonance, lower root side) | for eps_h: K_h(n) enclosure, tau_n(K_h) enclosure']
    ehs = ['0.01', '0.005', '0.003', '0.002']
    for n in range(4, 21):
        Kr, b = Kn(n)
        # depth at the resonance level, evaluated at the UPPER root of K = K_n
        lo, hi = arb(1)/3 + arb(2)**-60, arb('0.49')
        for _ in range(200):
            mid = arb((lo + hi).mid()/2)
            if K_of(mid) > Kr:
                lo = mid
            elif K_of(mid) < Kr:
                hi = mid
            else:
                break
        er = eps_of(n, lo.union(hi))
        row = '%2d | eps(K_n) in %s |' % (n, er.str(5, radius=False))
        for eh in ehs:
            ml, mh = bracket(n, arb(eh))
            Kenc = K_of(mh).union(K_of(ml))
            tau = (KSTAR/Kenc).log()/b**2
            row += ' %s: K_h=%s tau=%s;' % (eh, Kenc.str(9, radius=True), tau.str(5, radius=False))
        lines.append(row)
    txt = '\n'.join(lines) + '\n'
    print(txt)
    if out:
        (out / 'ho_cert_windows.txt').write_text(txt)


if __name__ == '__main__':
    main()
