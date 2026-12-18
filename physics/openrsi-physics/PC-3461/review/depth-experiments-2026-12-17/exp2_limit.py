"""Experiment 2: the limiting circle of BOUNDED_DEFICIT.md section 3 at a scaled level tau.

Scaled level tau = b^-2 log(K_*/K) (BOUNDED_DEFICIT.md eq. (1)); omega = (4 tau/15)^(1/4) > 1
(section 3, "Exact parametrization").  The limiting profile B(x) = lim Q/b on [-1, 1] solves
B_xxxx = -kappa B^(-3/2) with T = int dx/sqrt(B) = pi (eq. (19)).  With r = omega s,
ds = dx/sqrt(B), q = B_xx/(2 omega^2), z = sqrt(B):
    q'' = (q^2 - 1)/2,  q(0) = d0,  q'(0) = 0,       z'' = q z           (eq. (21))
    z = z0 (cos(phi) Y + sin(phi) q'),  Y = dq/dd0                         (eq. (22), t = tan phi)
    H(d0, phi) = s_+ + s_-  (first zeros of z right and left of 0) = pi omega   (eq. (23))
    int z dr = 2 omega,  kappa = omega^4 z0 cos(phi) (1 - d0^2),  kappa = 16 h^2/pi.
The circle is phi in [-pi/2, pi/2] for each sign of h; phi = +-pi/2 are the two affine (Kerr)
vertices, given in closed form by eq. (25): B = (1-x^2)(D1 - E1 x), D1 = (T_zeta/pi)^2,
E1 = D1 zeta, omega^4 = D1^2 (1 + 3 zeta^2).
Observables returned along the circle (same definitions as for the finite orders):
    sigL = B_x(-1), sigR = -B_x(1), rho = log(sigR/sigL), muL = U(-1), muR = U(1) with
    U = 5(B_xx + 2)/4, and |h|.

Run from this folder:  python3 -B exp2_limit.py   (prints a table of the circle at a few levels)
"""
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import ellipk


def osc(d0):
    """Integrate (q, q', Y, Y') from r = 0 to the first turning time R0 of q.  Dense output."""
    def rhs(r, v):
        q, qp, Y, Yp = v
        return [qp, 0.5 * (q * q - 1), Yp, q * Y]

    def turn(r, v):
        return v[1]
    turn.direction = 1
    turn.terminal = True
    sol = solve_ivp(rhs, (0, 200), [d0, 0, 1, 0], method='DOP853', rtol=1e-13, atol=1e-15,
                    dense_output=True, events=turn)
    R0 = sol.t_events[0][0] if len(sol.t_events[0]) else sol.t[-1]
    return sol.sol, R0


def first_zero(f, R0, n=400):
    rr = np.linspace(1e-12, R0, n)
    v = f(rr)
    idx = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
    if len(idx) == 0:
        return R0
    i = idx[0]
    return brentq(f, rr[i], rr[i + 1], xtol=1e-14)


def observables_at(sol, d0, phi, omega):
    c, s = np.cos(phi), np.sin(phi)
    fR = lambda r: c * sol(r)[2] + s * sol(r)[1]          # z on r > 0
    fL = lambda r: c * sol(r)[2] - s * sol(r)[1]          # z(-r) on r > 0
    R0 = sol.t_max                                        # first turning time, set by the caller
    sp, sm = first_zero(fR, R0), first_zero(fL, R0)
    area = quad(fR, 0, sp, epsabs=1e-14, epsrel=1e-13, limit=200)[0] + \
        quad(fL, 0, sm, epsabs=1e-14, epsrel=1e-13, limit=200)[0]
    Z0 = 2 * omega / area
    vp, vm = sol(sp), sol(sm)
    qpp = lambda q: 0.5 * (q * q - 1)
    dR = c * vp[3] + s * qpp(vp[0])                      # dz/dr at the right zero (negative)
    dL = -c * vm[3] + s * qpp(vm[0])                     # dz/dr at the left zero (positive)
    sigR = -2 * omega * Z0 * dR
    sigL = 2 * omega * Z0 * dL
    kappa = omega**4 * Z0 * c * (1 - d0 * d0)
    return dict(d0=d0, phi=phi, sigL=sigL, sigR=sigR, rho=np.log(sigR / sigL),
                muL=2.5 * (omega**2 * vm[0] + 1), muR=2.5 * (omega**2 * vp[0] + 1),
                h=np.sqrt(max(np.pi * kappa / 16, 0.0)), H=sp + sm)


def kerr_vertex(omega):
    """Closed-form affine vertex of the limiting circle (eq. (25)), zeta > 0 branch."""
    Tz = lambda z: 2 / np.sqrt(1 + z) * ellipk(2 * z / (1 + z))      # int_0^pi (1 + z cos v)^-1/2 dv
    f = lambda z: (Tz(z) / np.pi)**4 * (1 + 3 * z * z) - omega**4
    zeta = brentq(f, 0.0, 1 - 1e-12, xtol=1e-15) if f(0) < 0 else 0.0
    D1 = (Tz(zeta) / np.pi)**2
    E1 = D1 * zeta
    return dict(zeta=zeta, D1=D1, E1=E1, sigL=2 * (D1 + E1), sigR=2 * (D1 - E1),
                rho=np.log((D1 - E1) / (D1 + E1)), muL=1.25 * (2 - 2 * D1 - 6 * E1),
                muR=1.25 * (2 - 2 * D1 + 6 * E1), h=0.0, phi=np.pi / 2)


def d_range(omega):
    """d_min: H(d_min, 0) = pi omega;  d_max: R0(d_max) = pi omega."""
    def H0(d0):
        sol, R0 = osc(d0)
        return 2 * first_zero(lambda r: sol(r)[2], R0)

    def R0f(d0):
        return osc(d0)[1]
    goal = np.pi * omega
    dmin = brentq(lambda d: H0(d) - goal, -1 + 1e-9, 1 - 1e-9, xtol=1e-14)
    dmax = brentq(lambda d: R0f(d) - goal, -1 + 1e-9, 1 - 1e-9, xtol=1e-14)
    return dmin, dmax


def limit_circle(tau, npts=60):
    """Points on one half (phi >= 0) of the limiting circle at level tau, from the symmetric point
    (phi = 0) to the affine vertex (phi = pi/2).  The other half is the reflection rho -> -rho."""
    omega = (4 * tau / 15)**0.25
    dmin, dmax = d_range(omega)
    # cluster near d_max, where phi -> pi/2 quickly
    u = np.linspace(0, 1, npts)
    d0s = dmin + (dmax - dmin) * (1 - (1 - u)**2)
    pts = []
    for d0 in d0s[:-1]:
        sol, R0 = osc(d0)
        sol.t_max = R0
        Hgoal = np.pi * omega

        def Hphi(p):
            c, s = np.cos(p), np.sin(p)
            return first_zero(lambda r: c * sol(r)[2] + s * sol(r)[1], R0) + \
                first_zero(lambda r: c * sol(r)[2] - s * sol(r)[1], R0) - Hgoal
        if abs(d0 - dmin) < 1e-12:
            phi = 0.0
        else:
            hi = np.pi / 2 - 1e-9
            if Hphi(hi) > 0:
                continue
            phi = brentq(Hphi, 0.0, hi, xtol=1e-13)
        pts.append(observables_at(sol, d0, phi, omega))
    pts.append(kerr_vertex(omega))
    return omega, dmin, dmax, pts


if __name__ == '__main__':
    for tau in [3.8, 5.0, 10.0, 20.0, 40.0]:
        omega, dmin, dmax, pts = limit_circle(tau, npts=12)
        print(f'tau={tau:6.2f} omega={omega:.6f} d_min={dmin:.6f} d_max={dmax:.6f}  '
              f'eps_inf=exp(-pi omega)={np.exp(-np.pi * omega):.4g}')
        for p in pts:
            print('   phi=%.4f rho=%+.6f sigL=%.6f sigR=%.6f muL=%+.5f muR=%+.5f |h|=%.6f' % (
                p['phi'], p['rho'], p['sigL'], p['sigR'], p['muL'], p['muR'], p['h']))
