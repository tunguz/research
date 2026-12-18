"""CERTIFIED evaluation (arb) of the limiting Kerr vertex against the focal distance of the oval at A_hom.

Model (stated in README section 2, 'The corner'): in the limit K -> K_* the order set at scaled level
omega_hat (depth eps = exp(-pi omega_hat), tau = 15 omega_hat^4/4) crosses the mu-axis of the scaled axis plane
at its smaller-slope Kerr vertex
    mu_K = (U_s - 2.5 (1 + omega_hat^2))/omega_hat^2,   U_s = 1.25 (2 - 2 D1 + 6 E1),
with the affine limit of BOUNDED_DEFICIT.md eq. (25): B = (1 - x^2)(D1 - E1 x), D1 = (T_zeta/pi)^2, E1 = D1 zeta,
omega_hat^4 = D1^2 (1 + 3 zeta^2), T_zeta = int_0^pi (1 + zeta cos v)^(-1/2) dv = 2 K(2 zeta/(1+zeta))/sqrt(1+zeta)
(K = complete elliptic integral, parameter convention). The limit of the stable curve is the oval (2) of
NEAR_EXTREMAL.md, C0 nu^2 = -mu sqrt(1 + 2 mu/15), whose radius of curvature at A_hom = (0, 0) is
rho0 = 1/(2 C0) with C0 = sqrt(30)/pi (RATIO_INTERLACING.md eq. (10), via the survey; explicit there).
The normal of the oval at A_hom is the mu-axis, so a normal-tube collar with tube factor f can contain the
order set at A_hom only if |mu_K| < f rho0.

Certified here (given the model): for f = 0.5, 0.8, 1 the level omega_f with |mu_K(omega_f)| = f rho0 is
enclosed, hence the depth eps_f = exp(-pi omega_f) above which the vertex condition fails; and the value
|mu_K| at eps = 1e-2 (tau = 17.3) is enclosed and compared with rho0. The mapping to (mu, nu) is my own
leading-order derivation (WRITTEN ARGUMENT, constants explicit, README section 2); the arithmetic is arb.

Run:  python3 ho_cert_vertex.py [OUT]
"""
import pathlib
import sys

from flint import acb, arb, ctx

ctx.prec = 120
C0 = arb(30).sqrt()/arb.pi()
RHO0 = 1/(2*C0)


def Tz(z):
    return 2*acb(2*z/(1 + z)).elliptic_k().real/(1 + z).sqrt()


def lhs(z):
    D1 = (Tz(z)/arb.pi())**2
    return D1**2*(1 + 3*z*z)


def zeta_of(om):
    """Bracket zeta in (0, 1) with lhs(zeta) = om^4 (lhs increasing in zeta > 0)."""
    target = om**4
    lo, hi = arb(0), arb('0.999999')
    assert lhs(lo) < target and lhs(hi) > target
    for _ in range(90):
        mid = arb((lo + hi).mid()/2)
        v = lhs(mid)
        if v < target:
            lo = mid
        elif v > target:
            hi = mid
        else:
            break
    return lo.union(hi)


def muK(om):
    z = zeta_of(om)
    D1 = (Tz(z)/arb.pi())**2
    E1 = D1*z
    Us = arb('1.25')*(2 - 2*D1 + 6*E1)
    return (Us - arb('2.5')*(1 + om**2))/om**2


def root(f):
    """omega_f with |mu_K| = f rho0; |mu_K| decreases with omega (checked at the bracket ends)."""
    g = lambda om: -muK(om) - f*RHO0
    lo, hi = arb('1.05'), arb('3.0')
    assert g(lo) > 0 and g(hi) < 0
    for _ in range(60):
        mid = arb((lo + hi).mid()/2)
        v = g(mid)
        if v > 0:
            lo = mid
        elif v < 0:
            hi = mid
        else:
            break
    return lo.union(hi)


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else None
    lines = ['# CERTIFIED arithmetic (arb, prec 120) in the limit model described in the docstring',
             'rho0 = 1/(2 C0) = %s' % RHO0.str(12)]
    om1 = (arb(4)*arb('17.3')/15)**arb('0.25')
    eps1 = (-arb.pi()*om1).exp()
    m1 = muK(om1)
    lines.append('tau = 17.3 (eps = %s): mu_K = %s, |mu_K|/rho0 = %s' % (eps1.str(6), m1.str(10), (-m1/RHO0).str(6)))
    om2 = arb(100).log()/arb.pi()
    m2 = muK(om2)
    lines.append('eps = 1e-2 exactly (omega_hat = log(100)/pi): mu_K = %s, |mu_K|/rho0 = %s'
                 % (m2.str(10), (-m2/RHO0).str(6)))
    for f in ['0.5', '0.8', '1']:
        om = root(arb(f))
        tau = arb(15)*om**4/4
        eps = (-arb.pi()*om).exp()
        lines.append('f = %s: |mu_K| = f rho0 at omega_hat in %s, tau in %s, eps in %s'
                     % (f, om.str(8, radius=True), tau.str(6), eps.str(6, radius=True)))
    txt = '\n'.join(lines) + '\n'
    print(txt)
    if out:
        (out / 'ho_cert_vertex.txt').write_text(txt)


if __name__ == '__main__':
    main()
