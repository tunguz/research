"""Arb enclosures for quadratic dragging at fixed boundary latitude."""
import sys

import sympy as p
from flint import ctx, arb, arb_mat

from shape import HERE, t, R, eq, Seed

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

size = 21
I = p.eye(size)


def augmented(A, F, initial):
    """Add the three known forcing functions and construct the adjoint."""
    assert F.diff(R, 3).is_zero_matrix
    cols = F.subs(R, 0).row_join(F.diff(R).subs(R, 0)).row_join(F.diff(R, 2)/2)
    bottom = p.Matrix([[0, 0, 0], [t**3/3, -1, 0], [0, 2*t**3/3, -2]])
    A = A.row_join(cols).col_join(p.zeros(3, 18).row_join(bottom))
    ini = initial.col_join(p.Matrix([1, 0, 0]))
    assert (A.subs(t, 0)*ini).is_zero_matrix
    end = A.subs(t, 1)
    left, = (end.T-I).nullspace()
    right, = (end-I).nullspace()
    assert right/right[1] == I[:, 1]
    left = left/left[1]
    assert end.eigenvals() == {-3: 1, -2: 5, -1: 9, 0: 5, 1: 1}
    # Balance the equations to reduce the infinity norms.
    scale = [p.Rational(1, 32), p.S.One, p.Rational(1, 4)]
    S = p.diag(*([i/j for i in scale for j in scale]*2 + [p.Integer(10**6)]*3))
    A = (S*A*S.inv()).applyfunc(p.expand)
    adj = A.subs(t, 1-t).T - (1-t)*I
    return blocks(A), S*ini, blocks(adj), S.inv()*left


def blocks(A):
    terms = [A.applyfunc(lambda a: a.expand().coeff(t, k)) for k in range(7)]
    assert (A-sum((t**k*a for k, a in enumerate(terms)), p.zeros(size))).expand().is_zero_matrix
    return terms


def real(a):
    return arb(int(a.p))/int(a.q)


def to_ball(a):
    return arb_mat(a.rows, a.cols, [real(x) for x in a])


def coeffs(A, v, N=280):
    """Return the analytic solution at 1/2, including its geometric tail."""
    w = [a/2**k for k, a in enumerate(A)]
    norms = [max(sum(abs(a[i, j]) for j in range(size)) for i in range(size)) for a in w]
    assert N+1 > norms[0]
    assert (p.Rational(N, 2)+sum(norms[1:]))*4 < 3*(N+1-norms[0])
    w = list(map(to_ball, w))
    eye = to_ball(I)
    series = [to_ball(v)]
    for j in range(1, N+1):
        b = series[-1]*(j-1)/2
        for k in range(1, min(j, len(w)-1)+1):
            b += w[k]*series[-k]
        series.append((j*eye-w[0]).solve(b))
    err = 18*max(abs(x).upper() for b in series[-6:] for x in b.entries())
    total = sum(series, arb_mat(size, 1))
    return arb_mat(size, 1, [a+arb(0, err) for a in total.entries()])


def coefficient(seed, j, N=280):
    """Return the pole and observable per squared amplitude."""
    s, h = seed.s, seed.h
    B = -3*h*(4*s*s+5*s+2)/(4*s*(s+1))
    J = 3*eq.c*p.sqrt((1+2*eq.s)/(2*eq.s))
    J1 = J.diff(eq.s).subs(eq.s, s)
    J = J.subs(eq.s, s)
    C = 9*(2*s+1)*h*(3*s+2)*(5*s+6)/(16*s*(s+1)*(5*s+2)*(5*s+3))
    E = eq.e.subs(eq.s, s)
    A, v, Ba, u = augmented(*seed.system(j), seed.horizon(j))
    # w=(1-t) w_hat. This factor at the midpoint is essential.
    w = coeffs(Ba, u, N).transpose()/2
    q = (w*coeffs(A, v, N))[0, 0]
    f, _ = seed.angular[j]
    slope = -q/(real(h)*real(E).sqrt()) + real(f*(-B+C*(2*seed.L-j*(j+1))))*real(J**2).sqrt()
    if j == seed.ell:
        slope += real(seed.s1*J1/J)*real(J**2).sqrt()
        # Apply the same adjoint to the exact first-order solution.
        v0, = A[0][:18, :18].nullspace()
        v0 = (-2*v0/v0[4]).col_join(p.zeros(3, 1))
        linear = (w*coeffs(A, v0, N))[0, 0]
        assert linear.contains(real(-3*s*(s+1)*(2*s+1)*h**2))
        assert linear.rad() < arb("1e-22")
    assert q.rad() < arb("1e-20") and slope.rad() < arb("1e-20")
    return q, slope


def tau_conversion(seed):
    """Match the full second-order log Hopf length to the even horizon."""
    sys.path.insert(0, str(HERE.parents[1]))
    import physics_series

    x = physics_series.x
    (g0, g1, g2), (q0, q1, _) = physics_series.profile(1, 2)
    assert seed.s1 == seed.h**2*105*p.integrate(g1, (x, -1, 1))/2
    P = p.legendre(4, x)
    b0 = 2*g0*(1-g0)
    b1 = (q0*g1.diff(x)).diff(x) + (2-4*g0)*g1
    b2 = ((q0*g2.diff(x) + q1*g1.diff(x)).diff(x) - q0*g1.diff(x)**2/g0
          + (2-4*g0)*g2 - 2*g1**2)
    assert (b1/b0 + 2*P/105).expand().diff(x) == 0
    u1 = seed.k1.subs({t: 0, R: 0})/105 * p.integrate(P, (x, -1, x))
    logb = (b2/b0 - (b1/b0)**2/2 + u1*b1.diff(x)/b0).expand()
    a2 = -p.Rational(256859, 3006003000)
    for j in seed.degrees:
        coeff = p.integrate(logb*p.legendre(j, x), (x, -1, 1))*(2*j+1)/2
        U = p.Matrix(3, 3, seed.horizon(j)[:9])
        assert U.is_lower
        assert coeff == U[1, 1]/105**2 - (2*a2 if j == 4 else 0)
    return a2


def check():
    from constraints import check_constraints

    ctx.prec = 384
    s1 = p.Rational(1134, 3575)
    seed = Seed(4, (33750*R + 5625*t**2 + 8100*t - 392)/840, s1)
    a2 = tau_conversion(seed)
    J = real(9*seed.h**2*(1+2*seed.s)/(2*seed.s)).sqrt()
    expected = {2: "276.069423285618477", 4: "92.403825123916658",
                6: "-746.991036684026804", 8: "-530.129837815835735"}
    print("n=1, ds/deps =", s1, "eps[tau²] =", a2, "linear tau", (J/105).str(20))
    for j in seed.degrees:
        check_constraints(seed, j)
        q, slope = coefficient(seed, j)
        assert abs(slope-arb(expected[j])) < arb("5e-16")
        print(j, "pole", q.str(24), "eps^2", slope.str(24))
        tau2 = slope/105**2 + (real(a2)*J if j == 4 else 0)
        print("  tau^2", tau2.str(20))


if __name__ == "__main__":
    check()
