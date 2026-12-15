"""Exact coordinate Ricci and radial reduction for the neutral j=2 harmonic."""

from itertools import product
from functools import lru_cache
import sympy as S

s = S.Rational(7, 5)
omega2 = 1 + 1 / (2 * s)
y, lam = S.symbols("y lam")
x = s + y
a = x + 1 + 2 * s
D = x * x + s * s * (1 + 2 * s)
A = x * a / (omega2 * D)
b = D / x**2
N2 = x / (4 * a)
alpha2 = (x * D / (4 * a**2) * omega2).subs(y, 0)
beta_ratio = (1 / (2 * x) + x / D - 1 / a).subs(y, 0)
ii = range(4)
pairs = [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]
# components in (time, Hopf, dmu, dphi). Last three amplitudes are trace, plus, cross.
q = S.symbols("q:10")
p = S.symbols("p:10")


def mat(c):
    return S.Matrix(
        [
            [c[0], c[1], c[2], c[3]],
            [c[1], c[4], c[5], c[6]],
            [c[2], c[5], c[7] + c[8], c[9]],
            [c[3], c[6], c[9], c[7] - c[8]],
        ]
    )


def unpack(h):
    return [h[i, j] for i, j in pairs[:7]] + [
        (h[2, 2] + h[3, 3]) / 2,
        (h[2, 2] - h[3, 3]) / 2,
        h[2, 3],
    ]


def intrinsic():
    t, h, z, mu = S.symbols("t h z mu")
    v = 1 - mu * mu
    Y = (3 * mu**2 - 1) / 2
    G = 3 * mu
    J = 3 * S.S.One / 2
    # time and Hopf coordinate are constant linear combinations on each slice
    L = S.eye(4)
    L[1, 3] = mu / 2
    g = L.T * S.diag(-t, h, 1 / (4 * v), v / 4) * L
    inv = g.inv().applyfunc(S.factor)

    def tensor(c):
        m = mat(c)
        for i, j in pairs:
            w = Y if j < 2 else G * v ** (j - 2) if i < 2 else J * v ** (i + j - 4)
            if i == j and i >= 2:
                m[i, i] = c[7] * Y * v ** (2 * i - 5) + (1 if i == 2 else -1) * w * c[8]
            else:
                m[i, j] = m[j, i] = m[i, j] * w
        return L.T * m * L

    H = tensor(q)

    @lru_cache(None)
    def ch(i, j, k):
        return (
            sum(
                inv[i, r]
                * (
                    (j == 2 and g[r, k].diff(mu) or 0)
                    + (k == 2 and g[r, j].diff(mu) or 0)
                    - (r == 2 and g[j, k].diff(mu) or 0)
                )
                for r in ii
            )
            / 2
        )

    def der(i, f):
        return z * f if i == 0 else f.diff(mu) if i == 2 else 0

    @lru_cache(None)
    def dc(i, j, k):
        return S.cancel(
            sum(
                inv[i, r]
                * (
                    der(j, H[r, k])
                    + der(k, H[r, j])
                    - der(r, H[j, k])
                    - 2 * sum(H[r, l] * ch(l, j, k) for l in ii)
                )
                for r in ii
            )
            / 2
        )

    def ric(i, j):
        return sum(
            der(k, dc(k, i, j))
            - der(j, dc(k, i, k))
            + sum(
                ch(k, k, l) * dc(l, i, j)
                + dc(k, k, l) * ch(l, i, j)
                - ch(k, j, l) * dc(l, i, k)
                - dc(k, j, l) * ch(l, i, k)
                for l in ii
            )
            for k in ii
        )

    def project(at):
        basis = S.Matrix([tensor(q)[i, j] for i, j in pairs]).subs(mu, at).jacobian(q)
        return (
            basis.inv()
            * S.Matrix([ric(i, j).subs(mu, at) for i, j in pairs]).jacobian(q)
        ).applyfunc(S.cancel)

    R = project(S.Rational(1, 2))
    pred = tensor(R * S.Matrix(q))
    # Check closure at all angles. No numerical angular quadrature.
    assert all(S.cancel(ric(i, j) - pred[i, j]) == 0 for i, j in pairs)
    # divergence and trace on the boundary
    T = inv * H
    dv = S.Matrix(
        [
            sum(
                der(j, T[j, i])
                + sum(ch(j, j, k) * T[k, i] - ch(k, j, i) * T[j, k] for k in ii)
                for j in ii
            )
            for i in ii
        ]
        + [T.trace()]
    )
    tt = dv.subs({mu: S.Rational(1, 2), h: 1, t: 1 / omega2, z: lam}).jacobian(q)
    free = [1, 3, 4, 6, 7]
    pivot = [0, 2, 5, 8, 9]
    assert tt[:, pivot].det() == S.Rational(4617, 28)
    Q0 = -tt[:, pivot].inv() * tt[:, free] * S.Matrix([q[i] for i in free])
    assert all(
        S.cancel(h) == 0
        for h in dv.subs({h: 1, t: 1 / omega2, z: lam}).subs(
            dict(zip([q[i] for i in pivot], Q0))
        )
    )
    return mat((R * S.Matrix(q))).subs({t: A, h: b, z: lam * x / y}), tt


def radial():
    ric, tt = intrinsic()
    print("intrinsic complete", flush=True)
    g = S.diag(-A, b, S.Rational(1, 4), S.Rational(1, 4))
    W = S.zeros(4)
    W[0, 0] = 1 - y / x
    W[1, 0] = x * ((x * x - s * s) / D).diff(y)

    def clean(M):
        return M.applyfunc(S.cancel)

    def radial_deriv(m):
        return y * m.diff(y) + W.T * m + m * W + (y / x) * m

    dg = clean(radial_deriv(g))
    U = clean(g.inv() * dg)
    H = mat(q)
    dH = radial_deriv(H) + mat(p)
    ddH = radial_deriv(dH) + radial_deriv(mat(p))
    # N is lapse of log(y), U=g^{-1} dot g
    l = -S.cancel(U.trace() / 2 - y * N2.diff(y) / (2 * N2))
    R0 = S.diag(0, 2 * b**2, 1 - b / 2, 1 - b / 2)
    assert clean(
        radial_deriv(dg) - 2 * N2 * (R0 / x + 4 * g) - l * dg - dg * U
    ) == S.zeros(4)
    gi = g.inv()
    # Unperturbed radial Hamiltonian constraint with Ric(g) = -4g.
    assert (
        S.cancel(
            (gi * R0).trace() / x + 12 - (U.trace() ** 2 - (U * U).trace()) / (4 * N2)
        )
        == 0
    )
    dU = gi * (dH - H * U)
    dR = (gi * (ric - H * gi * R0)).trace() / x
    ham = dR + ((U * dU).trace() - U.trace() * dU.trace()) / (2 * N2)
    rhs = (
        2 * N2 * (ric / x + 4 * H - ham * g / 6)
        - dU.trace() * dg / 2
        + l * dH
        + dH * U
        + U.T * dH
        - U.T * H * U
        - ddH
    )
    M = S.Matrix(unpack(rhs)).jacobian(q + p)
    print("simplifying", flush=True)
    M = M.applyfunc(S.cancel)
    den = S.lcm([S.denom(t) for t in M], y)
    print("denominator", S.factor(den), flush=True)
    # Select a primitive denominator, retaining the double horizon zero.
    den = S.Poly(den, y).primitive()[1].as_expr()
    num = (den * M).applyfunc(S.cancel)
    assert all(S.denom(t).is_number for t in num)
    return den, num, tt


def coefficients():
    den, num, tt = radial()
    polys = (
        [S.Poly(den, y, lam)]
        + [S.Poly(t, y, lam) for t in num]
        + [S.Poly(t, y, lam) for t in tt]
    )
    data = [
        [(*powers, int(c.p), int(c.q)) for powers, c in pol.terms() if c]
        for pol in polys
    ]
    return data


def export():
    data = coefficients()
    with open("coeffs.py", "w") as out:
        print('"""Exact integer lists generated by reduce.py."""', file=out)
        print("data = [", file=out)
        for line in data:
            print("   ", line, ",", file=out)
        print("]", file=out)


def matching(at=1):
    # intrinsic coordinates of the corotating chart at u=log(y), without
    # the time / Hopf shear used in intrinsic(). u is the normal coordinate.
    mu = S.symbols("mu")
    m = S.Rational(1, 2)
    v = 1 - mu**2
    Y = (3 * mu**2 - 1) / 2
    G = 3 * mu
    L = S.eye(4)
    L[0, 0] = y / x
    L[1, 0] = (x * x - s * s) / D
    L[1, 3] = mu / 2
    g = (x * L.T * S.diag(-A, b, 1 / (4 * v), v / 4) * L).applyfunc(S.cancel)
    hh = mat(q)
    for i, j in pairs:
        fac = (
            Y
            if j < 2
            else G * v ** (j - 2) if i < 2 else S.Rational(3, 2) * v ** (i + j - 4)
        )
        if i == j and i >= 2:
            hh[i, i] = q[7] * Y * v ** (2 * i - 5) + (1 if i == 2 else -1) * fac * q[8]
        else:
            hh[i, j] = hh[j, i] = hh[i, j] * fac
    hh = x * L.T * hh * L

    def d(f):
        return y * f.diff(y)

    def ev(f):
        return f.subs(y, at)

    def components(h):
        return S.Matrix([h[i, j] for i, j in pairs]).subs(mu, m)

    C = components(hh).jacobian(q)
    # contravariant displacement in coordinates u,time,Hopf,mu,phi
    t = S.symbols("a:5")
    U = t[0] * Y
    X = S.Matrix([t[1] * Y, t[2] * Y - mu * t[4] * G / 2, t[3] * v * G, t[4] * G])

    def J(X):
        return S.Matrix(
            4, 4, lambda i, j: lam * X[i] if j == 0 else X[i].diff(mu) if j == 2 else 0
        )

    def lie(g, X):
        return X[2] * g.diff(mu) + J(X).T * g + g * J(X)

    V = U * d(g) + lie(g, X)
    dX = -ev(N2) * ev(g).inv() * S.Matrix([lam * U, 0, U.diff(mu), 0])
    dV = ev(d(V)) - ev(d(N2) / (2 * N2) * U * d(g)) + lie(ev(g), dX)
    Q = ev(C).inv() * components(ev(V))
    P = ev(C).inv() * (components(dV) - ev(d(C)) * Q)
    gauge = Q.col_join(P).jacobian(t)
    # Check the entire angular gauge jet, including its radial derivative.
    assert all(S.cancel(r) == 0 for r in ev(V) - ev(hh).subs(dict(zip(q, Q))))
    assert all(
        S.cancel(r) == 0
        for r in dV - ev(d(hh)).subs(dict(zip(q, Q))) - ev(hh).subs(dict(zip(q, P)))
    )
    # constraint symbol on DQ when Q vanishes
    inv = ev(g).inv()
    U0 = inv * ev(d(g))
    T = inv * ev(hh)
    B = T - T.trace() * S.eye(4)

    def ch(i, j, k):
        h = ev(g)
        return (
            sum(
                inv[i, r]
                * (
                    (j == 2 and h[r, k].diff(mu) or 0)
                    + (k == 2 and h[r, j].diff(mu) or 0)
                    - (r == 2 and h[j, k].diff(mu) or 0)
                )
                for r in ii
            )
            / 2
        )

    V = S.Matrix(
        [
            lam * B[0, i]
            + B[2, i].diff(mu)
            + sum(
                ch(j, j, k) * B[k, i] - ch(k, j, i) * B[j, k]
                for j, k in product(ii, repeat=2)
            )
            for i in ii
        ]
        + [(U0 * B).trace()]
    )
    return gauge, V.subs(mu, m).jacobian(q)


def junction():
    gauge, F = matching()
    drop = (0, 1, 2, 5, 9)
    assert S.cancel(F[:, drop].det()) == S.Rational(87723, 7688)
    assert S.cancel(gauge[[0, 2, 5, 6, 9], :].det()) == S.Rational(36782585, 54205632)
    polys = [S.Poly(t, lam) for t in gauge]
    terms = [
        [(powers[0], int(c.p), int(c.q)) for powers, c in pol.terms() if c]
        for pol in polys
    ]
    return drop, terms


def export_match():
    drop, terms = junction()
    with open("junction.py", "w") as out:
        print(
            '"""Constraint pivot columns and gauge polynomials generated by reduce.py."""',
            file=out,
        )
        print("drop =", drop, file=out)
        print("terms = [", file=out)
        for line in terms:
            print("   ", line, ",", file=out)
        print("]", file=out)


if __name__ == "__main__":
    export_match()
    export()
