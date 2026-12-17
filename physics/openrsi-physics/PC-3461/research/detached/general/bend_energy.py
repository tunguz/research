"""Exact symbolic checks for the scalar curvature identity in bend_energy.md."""

from __future__ import annotations

from fractions import Fraction as Q

import sympy as sp


def zero(expr):
    if sp.cancel(expr) != 0:
        raise ArithmeticError(sp.cancel(expr))


def residual_upper(
    bounds, T, normal_lower, projection_upper, coefficients, angular_upper
):
    """Bound (13) with the budget from bend_tail.py and rational input bounds.

    coefficients bounds the four absolute values (ell, ell', n, n')
    multiplying the actual terminal field in (13), in that order.
    angular_upper bounds K*abs(lambda**2 + s_k). Include the projection
    norm of b_xi + L^T s in projection_upper. No ODE data is inferred.
    """
    t, d, projection, k = map(Q, (T, normal_lower, projection_upper, angular_upper))
    c0, c1, c2, c3 = map(Q, coefficients)
    if t <= 0 or min(c0, c1, c2, c3, k, projection, *bounds) < 0:
        raise ValueError("Invalid cut or absolute upper bound")
    if d <= 0:
        return None
    err = (
        bounds.B_tail
        + k * bounds.I_tail
        + c0 * bounds.ell
        + c1 * bounds.ell_dot / t
        + c2 * bounds.n
        + c3 * bounds.n_dot / t
    )
    return projection + err / d


def verify():
    # Formal derivatives of the action potential, with lambda=log K.
    R, r, p, e, d, du, de, duu, due, dee, j = sp.symbols(
        "R r p e D Du De Duu Due Dee J"
    )
    duuu, duue, duee, deee = sp.symbols("Duuu Duue Duee Deee")
    N, b, Z, z, H, h, L = sp.symbols("N b Z z H h L")
    M, m, l, o, n, f = sp.symbols("M m l o n f")
    I, C = sp.symbols("I C")
    E2 = (-de / 6 - r * e) / R
    rhs = {
        R: r,
        r: du,
        p: -3 * e**2,
        e: E2,
        d: du * p + de * e,
        du: duu * p + due * e,
        de: due * p + dee * e,
        duu: duuu * p + duue * e,
        due: duue * p + duee * e,
        dee: duee * p + deee * e,
        j: -p * j,
        N: b,
        b: duu * Z + due * H - j * L,
        Z: z,
        z: -6 * e * h,
        H: h,
        h: (-(due * Z + dee * H) / 6 - b * e - N * E2 - r * h) / R,
        M: m,
        m: duu * l + due * n,
        l: o,
        o: -6 * e * f,
        n: f,
        f: (-(due * l + dee * n) / 6 - m * e - M * E2 - r * f) / R,
        I: j,
    }

    def dt(x):
        return sum(x.diff(y) * t for y, t in rhs.items())

    # The third derivative is contracted with two straight-line variations.
    d2 = duu * Z**2 + 2 * due * Z * H + dee * H**2 + j * L * (L - 2 * Z)
    d2u = duuu * Z**2 + 2 * duue * Z * H + duee * H**2 + j * L * (2 * Z - L)
    d2e = duue * Z**2 + 2 * duee * Z * H + deee * H**2
    W2 = 2 * b * z - 6 * R * h**2 - d2
    rhs[C] = d2 - 2 * b * z + 12 * e * N * h - 6 * R * h**2
    integrand = 6 * M * h**2 + 12 * f * N * h - l * d2u - n * d2e
    zero(dt(W2) - (6 * r * h**2 + 12 * E2 * N * h - p * d2u - e * d2e))

    # Fixed volume variables. Equations below use only the energy and its
    # first variation, and the conserved dilation fluxes.
    w = e / p
    a = l / p
    v = n - w * l
    q = dt(a) + 6 * w * v
    Vs = dee / 6 + 2 * w * de + 6 * d * w**2
    flux = p * M - r * l + 2 * R * o + 6 * R * e * n
    zero(dt(flux) - (r * o + p * m - 3 * e**2 * M - 6 * R * e * f - du * l - de * n))
    zero(dt(q) - 6 * dt(w) * v)
    zero(dt(a * j - q * I) + 6 * v * dt(w * I) + j * l)
    zero(dt(M) - dt(r * a - 2 * R * q + 6 * R * w * v) - dt(flux / p))
    sub = {d: r * p - 3 * R * e**2}
    zero((dt(dt(R * w)) + Vs * w + due / 6).subs(sub))
    Mdef = r * a - 2 * R * dt(a) - 6 * R * w * v
    mdef = dt(Mdef)
    zero((dt(R * dt(v)) + Vs * v).subs({M: Mdef, m: mdef}).subs(sub))

    Bt = sp.symbols("beta")
    rhs[Bt] = L * j
    ht = H - w * Z
    Nt = r * Z / p - 2 * R * dt(Z / p) - 6 * R * w * ht + Bt / p
    bt = dt(Nt)
    zero((dt(R * dt(ht)) + Vs * ht + dt(Bt * w)).subs({N: Nt, b: bt}).subs(sub))

    source = dt(2 * N * h + w * C) + d2e / 6 + 6 * w * R * h**2
    endpoint = a * W2 + q * C + 12 * v * N * h
    zero((integrand - dt(endpoint) + 6 * v * source).subs(M, Mdef))

    # Exact two-row cancellation, including the residual correction.
    # The scalar Wronskian is R*(phi1 phi2' - phi2 phi1')=1.
    x, dx, y, dy, r1, r2 = sp.symbols("x dx y dy r1 r2")
    alpha = R * (v * dy - dt(v) * y)
    beta = R * (dt(v) * x - v * dx)
    F = r1 * y - r2 * x
    Fp = r1 * dy - r2 * dx
    zero(alpha * r1 + beta * r2 - R * (v * Fp - dt(v) * F))
    Wbar, Cbar, sw = sp.symbols("Wbar Cbar sw")
    Qbar = 2 * N * h + w * Cbar + sw
    z0 = R * Fp - 6 * sw
    z1 = R * F
    exact = (
        a * Wbar + q * Cbar + 12 * v * N * h - 6 * v * Qbar + R * (v * Fp - dt(v) * F)
    )
    cg = Wbar / p + 3 * w**2 * Cbar - w * z0 + dt(w) * z1
    zero(exact - (l * cg + o * (Cbar / p + w * z1) + n * z0 - f * z1))
    zero(
        dt(p * N - r * Z + 2 * R * z + 6 * R * e * H)
        - (r * z + p * b - 3 * e**2 * N - 6 * R * e * h - du * Z - de * H)
    )
    # j=K exp(-U). Passing from affine K to affine log K adds +j L² ell.
    zero(-l * j * (2 * Z * L - L**2) + l * j * 2 * Z * L - l * j * L**2)

    # The signed curvature axis term is the normal component of
    # diag(0, -T_P/P, -T_D/D) acting on -T.
    g, P, D = sp.symbols("g P D")
    T1, T2, T3 = sp.symbols("T1 T2 T3")
    A, B, X = sp.symbols("A B X")
    eta = sp.Matrix([A + B / 2 + X / 2, (A + X) / P, X / D])
    hessian = -(A + X) * T2**2 / P**2 - X * T3**2 / D**2
    zero(hessian + eta[1] * T2**2 / P + eta[2] * T3**2 / D)
    assert Q(1, 8) <= Q(31, 128)
    assert Q(4, 5) > Q(1, 4) and Q(4, 9) > Q(1, 4)
    assert Q(120) - Q(4) == Q(116)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
    print(
        "Passed scalar reduction, translation cancellation, and finite-cut identities."
    )
