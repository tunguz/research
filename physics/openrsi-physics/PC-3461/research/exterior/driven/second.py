"""n=0 driven problem. Run with assertions enabled. See README.md."""
from pathlib import Path
import sys

from flint import ctx
import sympy as p

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "deformed"))
from shape import Seed, t, R, mu, dot, tf, current, tr, br, D


def first_seed():
    # Pure degree-three tangent. The degree-six answer also applies with
    # an arbitrary degree-one Kerr tilt at first order.
    seed = Seed(3, 375*R/8 + 125*t**2/16 + 25*t/2 - p.Rational(9, 25))
    m = seed.s/seed.h
    assert p.expand((m*mu**3/6-m*mu/10)/m-p.legendre(3, mu)/15) == 0
    return seed


def additive_check(seed, j):
    """Derive the forced current with H=H0(I+eps X+eps² X2).

    Check the full rational forcing after changing variables to the
    logarithm. Project the tensor and scalar products by separate integrals.
    """
    Y, V, Z, C, k = seed.Y, seed.P, seed.Z, seed.C, seed.k1
    f, b = seed.angular[j]
    H, T = p.legendre(3, mu), p.legendre(j, mu)
    q = 1 - mu**2

    def proj(v, u):
        def integ(z):
            return p.integrate(p.expand(z), (mu, -1, 1))
        return integ(v*u)/integ(u**2)

    assert f == proj(H*H, T)
    assert b == proj(q*H.diff(mu)**2, q*T.diff(mu, 2))
    Lj = j*(j+1)
    assert 2*proj(q*H.diff(mu)**2, T) == (24-Lj)*f
    a = p.cancel(-b*tr(Y*Y)/4)
    beta = (2+t)*a + f*tr(Z*Y*Y-V*Y)/4  # k2 dot + tr(Z U2)/2
    force = (2*a*tf(C) + f*current(Y*V) - f*dot(k)*V
             - (beta-dot(a))*Z - f*seed.xi*(Lj*Y*Y/2+12*k*Y))
    force = p.Matrix([0]*9 + list(force)).applyfunc(p.cancel)
    A, F = seed.system(j)
    extra = (f*Y*Y/2).applyfunc(p.cancel)
    ev = (dot(extra) + br(Z-D, extra)).applyfunc(p.cancel)
    v = p.Matrix(list(extra)+list(ev))
    assert (force - F - dot(v) + A*v).applyfunc(p.cancel).is_zero_matrix
    return A, force, v


def horizon_check(seed):
    """Independent quadratic horizon comparison in the volume coordinate."""
    m = seed.s/seed.h
    q0 = (1-mu**2)/seed.h
    P3 = p.legendre(3, mu)
    g1 = m*P3
    q1 = p.integrate(p.integrate(6*g1, mu), mu)
    q1 -= ((1+mu)*q1.subs(mu, 1)+(1-mu)*q1.subs(mu, -1))/2
    assert all(q1.diff(mu).subs(mu, i) == 0 for i in [-1, 1])
    b, d = p.symbols("b d")
    w2 = b*mu+d*mu**3
    jac = q0*w2.diff(mu, 2)+4*q0.diff(mu)*w2.diff(mu)+28*g1*15
    w2 = w2.subs(p.solve(p.Poly(jac, mu).all_coeffs(), [b, d]))
    g2pp = -(q0*w2.diff(mu)+3*q0.diff(mu)*w2+45*q1.diff(mu))/10
    g2 = p.integrate(p.integrate(g2pp, mu), mu)
    assert p.expand(g2.diff(mu, 3)-m*w2-15*g1) == 0
    # A degree-zero integration constant cannot affect degrees 2,4,6.
    p0 = 2*m*(1-m)
    p1 = (q0*g1.diff(mu)).diff(mu)+(2-4*m)*g1
    assert p.expand(p1/p0+2*P3) == 0
    p2 = ((q0*g2.diff(mu)+q1*g1.diff(mu)).diff(mu)
          - q0*g1.diff(mu)**2/m + (2-4*m)*g2 - 2*g1**2)
    shift = seed.k1.subs({t: 0, R: 0})*p.integrate(P3, (mu, -1, mu))
    log_b = p2/p0 - (p1/p0)**2/2 + shift*p1.diff(mu)/p0
    for j in seed.degrees:
        expected = (2*j+1)*p.integrate(log_b*p.legendre(j, mu), (mu, -1, 1))/2
        assert expected == seed.horizon(j)[4], (j, expected, seed.horizon(j)[4])


def main():
    from source import coefficient, arb
    from constraints import check_constraints
    ctx.prec = 384
    seed = first_seed()
    horizon_check(seed)
    expected = {2: "0.508548838692655606", 4: "-0.976607812758171669",
                6: "-1.107756252591471689"}
    for j in seed.degrees:
        check_constraints(seed, j)
        additive_check(seed, j)
        raw, physical = coefficient(seed, j, N=352)
        assert abs(physical/225-arb(expected[j])) < arb("5e-18")
        print("degree", j, "raw", raw.str(25), "rotation per tau²",
              (physical/225).str(22))


if __name__ == "__main__":
    main()
