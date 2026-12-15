"""Coupling between the first non-Kerr harmonic and a Kerr spin split."""
from functools import lru_cache
from second import first_seed, D, t, R, dot, current, br, tr, tf, mu, p
from shape import eq


@lru_cache(None)
def tilt(seed):
    """Degree one in the gauge a=P1, k=0, using the horizon frame."""
    s, c, Z, C = seed.s, seed.h, seed.Z, seed.C
    assert s == p.Rational(3, 5)
    # The linear operator has just one L-dependent block.
    A = seed.system(2)[0].copy()
    A[9:, :9] -= 4*seed.xi*p.eye(9)
    F = p.Matrix([0]*9+list(2*tf(C)-(2+t)*Z)).applyfunc(p.expand)
    A0, A1, A2 = (A.applyfunc(lambda x: x.expand().coeff(t, i)) for i in range(3))
    # Direct evaluation of the seed frame congruence at the horizon.
    h = p.Matrix([[p.Rational(390625, 3193344), p.Rational(125, 168), -p.Rational(625, 2016)],
                  [p.Rational(125, 168), -p.Rational(48, 175), -p.Rational(24, 35)],
                  [-p.Rational(625, 2016), -p.Rational(24, 35), -p.Rational(3, 14)]])
    ini = p.Matrix(next(iter(p.linsolve((A0, -F.subs(t, 0))))))
    W0 = p.Matrix(3, 3, ini[:9])
    cond = list(h*W0-(h*W0).T) + [tr(Z*W0).subs(t, 0)-4,
                                   c*tr(C*W0).subs(t, 0)-4*c-2]
    sol, = p.solve(cond, list(ini.free_symbols), dict=True)
    v = [ini.subs(sol)]
    assert not v[0].free_symbols
    for j in range(1, 4):
        b = ((j-1)*p.eye(18)+A1)*v[-1] + F.applyfunc(lambda x: x.coeff(t, j))
        if j > 1:
            b += A2*v[-2]
        v.append((j*p.eye(18)-A0).inv()*b)
    V = v[0]+t*v[1]+t**2*v[2]+t**3/(1-t)*v[3]
    assert (dot(V)-A*V-F).applyfunc(p.cancel).is_zero_matrix
    W = p.Matrix(3, 3, V[:9])
    assert p.cancel(2+t-tr(Z*W)/2) == 0
    assert p.cancel(tr(C*W)/seed.xi-2*(6*t/seed.xi+2*c)-2) == 0
    assert all(q <= 0 for q in A0.charpoly().as_poly().ground_roots())
    return W, p.Matrix(3, 3, V[9:])


@lru_cache(None)
def angular(j):
    P = p.legendre(3, mu)
    H = p.legendre(j, mu)
    q = 1-mu**2

    def proj(v, u, w=p.S.One):
        def integ(z):
            return p.integrate(p.expand(z), (mu, -1, 1))
        return integ(w*v*u)/integ(w*u**2)

    f = proj(P*mu, H)
    b = proj(P.diff(mu), H.diff(mu, 2), q*q)
    d = proj(mu*P.diff(mu), H.diff(mu), q)
    e = proj(P, H.diff(mu), q)
    grad = proj(q*P.diff(mu), H)
    assert d+e == f and (d-e)*j*(j+1) == 10*f
    assert 2*grad == (14-j*(j+1))*f
    return f, b, d, e, grad


@lru_cache(None)
def mixed(seed, j):
    Y, V, Z, C, k, xi = seed.Y, seed.P, seed.Z, seed.C, seed.k1, seed.xi
    W, M = tilt(seed)
    f, b, d, e, grad = angular(j)
    a = p.cancel(b*(k-tr(Y*W)/2))
    beta = p.cancel((2+t)*a + e*dot(k) - (d-e)*tr(Z*br(Y, W))/4
                    - e*tr(V*W)/2 - d*tr(M*Y)/2)
    comm = (br(V, W)+br(M, Y)).applyfunc(p.cancel)/2
    rhs = (2*a*tf(C)+(dot(a)-beta)*Z
           + f*(tf(C*(2*Y+(Y*W+W*Y)/2))-current(comm)-dot(k)*M)
           + xi*(f*(5*br(Y, W)+24*Y-2*k*W)-grad*Y))
    A = seed.system(j)[0]
    F = p.Matrix([0]*9+list(rhs)).applyfunc(p.cancel)
    assert all(p.denom(x).is_Integer for x in F)
    ini = -A.subs(t, 0).inv()*F.subs({t: 0, R: 0})
    assert p.cancel(beta-tr(Z*p.Matrix(3, 3, ini[:9]))/2).subs({t: 0, R: 0}) == 0
    return A, F, ini, a, beta


@lru_cache(None)
def closed_mixed(seed, j):
    """Reconstruct and prove an elementary mixed solution at all radii."""
    A, F, v0, _, _ = mixed(seed, j)
    blocks = [A.applyfunc(lambda x: x.coeff(t, i)) for i in range(3)]
    assert F.diff(R, 2).is_zero_matrix
    rs = sum(t**i/(i*(i+1)) for i in range(3, 10))
    f = F.subs(R, rs).applyfunc(p.expand)
    v = [v0]
    for k in range(1, 10):
        rhs = f.applyfunc(lambda x: x.coeff(t, k)) + (k-1)*v[-1]
        for b in range(1, min(k, 2)+1):
            rhs += blocks[b]*v[-b]
        v.append((k*p.eye(18)-blocks[0]).inv()*rhs)
    # Recover the pole and coefficients of (1,t,t²)*R from orders 6..9.
    def weight(k, i):
        return 1/(p.Integer(k-i)*(k-i+1)) if k-i >= 3 else 0
    def row(k):
        return [1]+[weight(k, i) for i in range(3)]
    basis = p.Matrix([row(k) for k in range(6, 10)])
    weights = p.Matrix.hstack(*v[6:])*basis.T.inv()
    sol = weights*p.Matrix([1/(1-t), R, t*R, t*t*R])
    for k in range(6):
        sol += (v[k]-weights*p.Matrix(row(k)))*t**k
    sol = sol.applyfunc(p.cancel)
    assert (sol.subs({t: 0, R: 0})-v0).is_zero_matrix
    assert (dot(sol)-A*sol-F).applyfunc(p.cancel).is_zero_matrix
    return sol


def mixed_coefficient(seed, j):
    from source import augmented, coeffs, real, arb
    s, c = seed.s, seed.h
    Y, (W, _) = seed.Y, tilt(seed)
    f, _, _, _, grad = angular(j)

    def pole(X):
        r = ((1-t)*X).applyfunc(p.cancel).subs({t: 1, R: p.Rational(1, 3)})
        assert r == r[0, 1]*p.eye(3)[:, 0]*p.eye(3)[1, :]
        return r[0, 1]

    assert pole((Y*W+W*Y)/2) == pole(Y)
    ma = real(eq.e.subs(eq.s, s)).sqrt()
    B = -3*c*(4*s*s+5*s+2)/(4*s*(s+1))
    C = 9*(2*s+1)*c*(3*s+2)*(5*s+6)/(16*s*(s+1)*(5*s+2)*(5*s+3))
    J, K = -pole(Y)/c, -pole(W)/c  # Both to be divided by ma.
    assert K == -p.Rational(12, 25)
    A, v, Bmat, u = augmented(*mixed(seed, j)[:3])
    raw = (coeffs(Bmat, u, 352).transpose()*coeffs(A, v, 352))[0, 0]/2
    exact = pole(p.Matrix(3, 3, closed_mixed(seed, j)[:9]))
    assert (raw-real(exact)).contains(0)
    numerator = -exact/c-f*B*K+2*grad*(C*K-3*J/4)
    assert numerator == {2: p.Rational(5391, 250), 4: p.Rational(16053, 1250)}[j]
    print("exact mixed pole", exact, "rotation times sqrt(e)", numerator)
    # Numerator contribution f*J from exp is cancelled by the denominator.
    slope = (-raw/real(c)+real(-f*B*K+2*grad*(C*K-3*J/4)))/ma
    assert slope.rad() < arb("1e-20")
    return raw, slope


def main():
    from source import coefficient, real, ctx, arb
    from tilt_constraints import check_constraints
    ctx.prec = 384
    seed = first_seed()
    for j in seed.degrees:
        _, pure = coefficient(seed, j, N=352)
        change = arb(0)
        if j < 6:
            check_constraints(seed, j)
            raw, correction = mixed_coefficient(seed, j)
            print("degree", j, "mixed pole", raw.str(23), "mixed rotation", correction.str(23))
            change = -14*correction/75
        at_zero = pure/225 + change*real(p.Rational(3, 140))
        print("Q_%d(tau^2) =" % j, at_zero.str(19), "+", change.str(19), "* a")


if __name__ == "__main__":
    main()
