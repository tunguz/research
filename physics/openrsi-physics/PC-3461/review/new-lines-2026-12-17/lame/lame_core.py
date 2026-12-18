"""Closed forms (Jacobi / Weierstrass) for the K -> K_* limit of BOUNDED_DEFICIT.md section 3.

Limit oscillator (21):  q'' = (q^2 - 1)/2,  q(0) = d0,  q'(0) = 0,  -1 < d0 < 1;
Jacobi equation:         z'' = q z  (Lame equation, n = 3, spectral parameter B = 0).

Dictionary (WRITTEN ARGUMENT in README.md section 2; every formula is checked numerically by
lame_dictionary.py against the ODE and against the certified tables of the limit study):
    m = k^2 (elliptic parameter),  N = sqrt(1 - m + m^2),  lam = 1/(2 sqrt N),  x = lam r
    d0 = (2m - 1)/N,        m = 1/2 + 3 d0 / (2 sqrt(12 - 3 d0^2))
    q(r)  = (3 m cd^2(x|m) - 1 - m)/N   =  12 wp(r + w1 + w3; g2 = 1/12, g3)
    g3 = d0 (d0^2 - 3)/432,  R0 = w1 = K(m)/lam = 2 K(m) sqrt(N)   (half period = travel time)
    J(r) = int_0^r q = [(2 - m) x - 3 Eps(x) + 3 m sn(x) cd(x)] / (lam N),  Eps(x) = E(am x | m)
    Y(r)  = [q'(r) (J(r) + c3 r / 2) - 2 q^2 + c3 q + 4] / Nd,   c3 = d0 (d0^2 - 3),
            Nd = (1 - d0^2)(4 - d0^2)
All functions use mpmath at the working precision mp.dps.
"""
import mpmath as mp

mp.mp.dps = 30


def m_of_d0(d0):
    d0 = mp.mpf(d0)
    return mp.mpf(1) / 2 + 3 * d0 / (2 * mp.sqrt(12 - 3 * d0 ** 2))


def d0_of_m(m):
    return (2 * m - 1) / mp.sqrt(1 - m + m * m)


class Orbit:
    """The even solution q(r; d0) and its Jacobi fields in closed form."""

    def __init__(self, d0):
        self.d0 = mp.mpf(d0)
        d0 = self.d0
        self.m = m = m_of_d0(d0)
        self.N = mp.sqrt(1 - m + m * m)
        self.lam = 1 / (2 * mp.sqrt(self.N))
        self.K = mp.ellipk(m)
        self.E = mp.ellipe(m)
        self.Kp = mp.ellipk(1 - m)
        self.R0 = self.K / self.lam                      # real half-period w1
        self.w3 = self.Kp / self.lam                     # |imaginary half-period|
        self.c3 = d0 * (d0 ** 2 - 3)
        self.Nd = (1 - d0 ** 2) * (4 - d0 ** 2)
        self.a0 = (1 - d0 ** 2) / 2
        self.g3 = d0 * (d0 ** 2 - 3) / 432
        self.qminus = (-d0 - mp.sqrt(12 - 3 * d0 ** 2)) / 2
        self.qplus = (-d0 + mp.sqrt(12 - 3 * d0 ** 2)) / 2
        # mean of q over a period
        self.qbar = ((2 - m) - 3 * self.E / self.K) / self.N

    # --- Jacobi helpers
    def _jac(self, x):
        m = self.m
        sn = mp.ellipfun('sn', x, m=m)
        cn = mp.ellipfun('cn', x, m=m)
        dn = mp.ellipfun('dn', x, m=m)
        return sn, cn, dn

    def eps(self, x):
        """Jacobi epsilon Eps(x) = int_0^x dn^2 = E(am x | m), any real x."""
        K = self.K
        j = mp.floor((x + K) / (2 * K))
        x0 = x - 2 * j * K
        sn, cn, dn = self._jac(x0)
        phi = mp.asin(max(min(sn, 1), -1))
        return 2 * j * self.E + mp.ellipe(phi, self.m)

    # --- the orbit
    def q(self, r):
        x = self.lam * r
        sn, cn, dn = self._jac(x)
        cd = cn / dn
        return (3 * self.m * cd ** 2 - 1 - self.m) / self.N

    def qp(self, r):
        x = self.lam * r
        sn, cn, dn = self._jac(x)
        m = self.m
        return -self.lam * 6 * m * (1 - m) / self.N * sn * cn / dn ** 3

    def J(self, r):
        """int_0^r q."""
        x = self.lam * r
        sn, cn, dn = self._jac(x)
        m = self.m
        return ((2 - m) * x - 3 * self.eps(x) + 3 * m * sn * cn / dn) / (self.lam * self.N)

    def I(self, r):
        return self.J(r) + self.c3 * r / 2

    def Y(self, r):
        q = self.q(r)
        return (self.qp(r) * self.I(r) - 2 * q * q + self.c3 * q + 4) / self.Nd

    def Yp(self, r):
        q = self.q(r)
        qpp = (q * q - 1) / 2
        return (qpp * self.I(r) + self.qp(r) * (-3 * q + 3 * self.c3 / 2)) / self.Nd

    def intY(self, s):
        """int_0^s Y dr (closed form, uses int q^2 = 2 q' + r)."""
        q, J = self.q(s), self.J(s)
        return (q * (J + self.c3 * s / 2) + self.c3 * J / 2 - 6 * self.qp(s) + s) / self.Nd

    def F0(self, r):
        """F0 = Y / (-q') on (0, R0): strictly decreasing from +inf to -inf (BOUNDED_DEFICIT (22))."""
        return self.Y(r) / (-self.qp(r))

    def s_of_t(self, t):
        """First positive zero of Y + t q' : F0(s) = t, s in (0, R0)."""
        lo, hi = mp.mpf(0), self.R0
        f = lambda r: self.F0(r) - t
        a, b = lo + (hi - lo) * mp.mpf('1e-25'), hi - (hi - lo) * mp.mpf('1e-25')
        # bisection then secant polish (F0 is monotone)
        for _ in range(60):
            c = (a + b) / 2
            if f(c) > 0:
                a = c
            else:
                b = c
        try:
            return mp.findroot(f, (a, b), solver='anderson')
        except ValueError:          # flat or noisy end of the bracket: finish by bisection
            while b - a > mp.mpf(10) ** (-mp.mp.dps + 2) * self.R0:
                c = (a + b) / 2
                if f(c) > 0:
                    a = c
                else:
                    b = c
            return (a + b) / 2

    def H(self, t):
        if t == mp.inf or t == -mp.inf:
            return self.R0
        return self.s_of_t(t) + self.s_of_t(-t)

    def area(self, t):
        """int over the positive interval (-s(-t), s(t)) of Y + t q'."""
        sp, sm = self.s_of_t(t), self.s_of_t(-t)
        return self.intY(sp) + self.intY(sm) + t * (self.q(sp) - self.q(sm))


# ----------------------------------------------------------------------------- vertex (Kerr) data
def T_zeta(z):
    z = mp.mpf(z)
    return 2 / mp.sqrt(1 + z) * mp.ellipk(2 * z / (1 + z))


def vertex_from_m(m):
    """Kerr vertex data in terms of the elliptic parameter m = 2 zeta/(1 + zeta) of the vertex."""
    K, E = mp.ellipk(m), mp.ellipe(m)
    zeta = m / (2 - m)
    tau = mp.mpf(15) / 4 * (2 * K / mp.pi) ** 4 * (1 - m + m * m)
    e = 2 * K ** 2 * m / mp.pi ** 2
    D1 = 2 * K ** 2 * (2 - m) / mp.pi ** 2
    dK = (E - (1 - m) * K) / (2 * m * (1 - m))
    dtau = mp.mpf(15) / 4 * (4 * (2 / mp.pi) ** 4 * K ** 3 * dK * (1 - m + m * m) + (2 * K / mp.pi) ** 4 * (2 * m - 1))
    de = 2 / mp.pi ** 2 * (2 * K * dK * m + K * K)
    return dict(zeta=zeta, tau=tau, e=e, D1=D1, rhoK=mp.log(1 - m), dmax=d0_of_m(m), dtau_de=dtau / de)


def vertex_from_tau(tau):
    tau = mp.mpf(tau)
    f = lambda m: vertex_from_m(m)['tau'] - tau
    a, b = mp.mpf('1e-30'), 1 - mp.mpf('1e-20')
    for _ in range(80):
        c = (a + b) / 2
        if f(c) < 0:
            a = c
        else:
            b = c
    m = mp.findroot(f, (a, b), solver='anderson')
    out = vertex_from_m(m)
    out['m'] = m
    return out
