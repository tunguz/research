"""Exact checks and a separate floating-point diagnostic for structural_slope.md."""

import json
from pathlib import Path

import sympy as sp

R = sp.Rational
M = sp.Matrix([[R(1, 2), 1, 0, 0], [1, R(4, 3), 1, 0], [0, 1, -2, 1], [0, 0, 1, -2]])
E = sp.Matrix([-4, 2, R(4, 3), R(2, 3)])
eta = sp.Matrix([0, 1, -R(1, 3), -R(2, 3)])
H = sp.Matrix([0, 1, -3, 3])


def check():
    assert M == M.T and sum(E) == sum(eta) == 0
    assert M * E == sp.zeros(4, 1) and M * eta == sp.ones(4, 1)
    s, h, length, u = sp.symbols("s h length u", positive=True)
    m, q = (2 - s) / 6, s * (1 - 2 * h) / 2
    factors = (m, m + q, m - q, 1 - 2 * m, 1 - m + q, 1 - m - q)
    ds = R(2, 3) * sum(f.diff(s) / f for f in factors)
    assert sp.cancel(ds.subs(s, 0)) == 0
    assert (
        sp.cancel(ds.diff(s) + R(2, 3) * sum((f.diff(s) / f) ** 2 for f in factors))
        == 0
    )
    a, b, pl, ph = sp.symbols("a b pl ph")
    variables = sp.Matrix([1 / (a + b), b / (a + b)])
    radial = -sp.Matrix([a, b]) * (a + b)
    jac = variables.jacobian([a, b])
    assert (jac * radial).applyfunc(sp.cancel) == sp.Matrix([1, 0])
    dy = -(a + b) * jac.T * sp.Matrix([pl, ph])
    assert sp.cancel(dy[0] - dy[1] - ph) == 0
    assert sp.cancel(dy[0] - (pl + b * ph) / (a + b)) == 0
    p, j = length * pl + h * ph, 3 * pl / 2
    V = sp.Matrix([0, 0, p + 2 * j / 3, -j / 3 - 2 * p])
    assert eta.dot(H) == E.dot(H) == 0
    assert sp.expand(eta.dot(V) - p) == sp.expand(E.dot(V) - pl) == 0
    mass = length * E - eta
    assert M * mass == -sp.ones(4, 1)

    # At fixed slopes 1/2,1/2 the homogeneous profile has
    # C_i = mass_i*u*(1-u)/2 and du/dsigma = u*(1-u)/2.
    # A time translation adds a multiple of (1-2u) to the log field.
    shift = sp.Symbol("shift")
    derivative = (-(s**2) * ds).subs({s: 1 / length, h: R(1, 2)})
    z = [ei / mi + shift * (1 - 2 * u) for ei, mi in zip(E, mass)]
    assert sp.cancel(E.dot(sp.Matrix(z)) - derivative) == 0
    assert sp.cancel(eta.dot(sp.Matrix(z)) - length * derivative) == 0
    integrated = [sp.Poly(zi**3, u, domain="EX").integrate() for zi in z]
    cubic = sum(mi * (f.eval(1) - f.eval(0)) for mi, f in zip(mass, integrated))
    assert sp.cancel(cubic + derivative.diff(length)) == 0
    # A finite change in length with a common time origin gives
    # Delta_i = log(1+dL*E_i/mass_i). Keep the four logs formal.
    dL = sp.Symbol("dL")
    logs = sp.Matrix(sp.symbols("d0:4"))
    chord = sum(ei * (dL * ei / mi - li) for ei, mi, li in zip(E, mass, logs))
    assert sp.cancel(chord + E.dot(logs) - derivative * dL) == 0
    r, e, dm, dp, lz, rz = sp.symbols("r e dm dp lz rz")

    def Vop(f):
        return e * f.diff(e) - r * f.diff(r)

    assert sp.cancel(Vop(e * r)) == 0
    kt = sp.log(e**2 * (1 - r**2))
    assert sp.cancel((1 - r**2) * Vop(kt) - 2) == 0
    left = dm * sp.log(e * (1 - r)) + dp * sp.log(e * (1 + r))
    length_from_law = (
        3 * (1 - r**2) / 4 * (a * (Vop(left) + lz) + (1 - a) * (2 * Vop(kt) + rz)) - 1
    )
    poly = dm * (1 + r) + dp * (1 - r)
    assert (
        sp.cancel(
            4 * (length_from_law - 2 + 3 * a) / (3 * a)
            - poly
            - (1 - r**2) * (lz + (1 - a) * rz / a)
        )
        == 0
    )
    L = 2 - 3 * a + 3 * a * poly / 4
    mm, qq = (2 - 1 / L) / 6, (2 * a - 1) / (2 * L)
    Y0 = 8 * mm * (mm**2 - qq**2) * (1 - 2 * mm) * ((1 - mm) ** 2 - qq**2)
    assert sp.cancel(Y0.diff(a).subs(a, 0) - poly / 32) == 0
    for dm0, dp0, sides in ((1, 0, (0, 1)), (2, 0, (0, 2)), (2, 1, (1, 2))):
        assert tuple(poly.subs({dm: dm0, dp: dp0, r: x}) / 2 for x in (-1, 1)) == sides
    print(
        "Exact mass, support, homogeneous chord, cubic and small-slope identities passed."
    )


def examples():
    import numpy as np
    from numpy.polynomial.legendre import leggauss
    from scipy.integrate import solve_ivp

    source = Path(__file__).resolve().parents[2] / "spectrum" / "profiles.json"
    profiles = json.loads(source.read_text())
    mat = np.asarray(M, float)
    target = np.asarray(E, float).ravel()

    # Integrate the log profile and the three left variations with fixed slope.
    def ode(t, state):
        X, velocity = state.reshape(2, 4, 4)
        C = np.exp(X[:, 0])
        C[0] *= -1
        field = X.copy()
        field[:, 0] = 1
        return np.stack([velocity, mat @ (C[:, None] * field)]).ravel()

    def integrate(profile, probe=False, requested=None):
        g, P, K = sum(profile["G"]), sum(profile["P"]), profile["K"]
        initial = np.zeros((2, 4, 4))
        initial[0, :, 0] = np.log([4, 6 * g, P / g, K / (g * P * P)]) - 38
        initial[0, 1:, 1:] = np.eye(3)
        h = requested[1] if requested else 0.5
        initial[1, :, 0] = 1 - h

        def tail(t, state):
            return state[:16:4].max() + 38

        tail.terminal, tail.direction = True, -1
        ivp = solve_ivp(
            ode,
            (-38 / (1 - h), 500),
            initial.ravel(),
            events=tail,
            method="DOP853",
            dense_output=True,
            rtol=2e-13,
            atol=5e-15,
        )
        assert ivp.status == 1
        axis_error = max(abs(ivp.y[16::4, -1] + h))
        # Independent Gauss integration on each adaptive step.
        u, weights = leggauss(12)
        widths = np.diff(ivp.t)[:, None] / 2
        nodes = (ivp.t[:-1, None] + widths * (u + 1)).ravel()
        X = ivp.sol(nodes)[:16].reshape(4, 4, -1)
        dC = np.exp(X[:, 0]) * (widths * weights).ravel()
        dC[0] *= -1
        L = -dC[0].sum() / 4
        mass_error = np.max(
            abs(dC.sum(axis=1) - L * target + np.asarray(eta, float).ravel())
        )
        if requested:
            raw = np.einsum("ik,ijk->ij", dC, X[:, 1:])
            jac = raw @ np.array([[1, 0, 0], [-1, 1, 0], [-1, -2, 1]])
            error = (
                dC.sum(axis=1) - requested[0] * target + np.asarray(eta, float).ravel()
            )
            return error, jac, axis_error
        # At h=1/2, A_h=0. Normalize the V column to dT=1 first.
        fields = np.einsum(
            "ijk,jm->imk", X[:, 1:], [[0.0, 1.0], [L + 1, -3.0], [-2 * L - 0.5, 3.0]]
        )
        columns = np.einsum("ik,imk->im", dC, fields)
        coeff, _, rank, _ = np.linalg.lstsq(columns, target, rcond=None)
        residual = np.linalg.norm(columns @ coeff - target)
        assert rank == 2
        Z = np.einsum("imk,m->ik", fields, coeff)
        I = np.sum(dC * Z**3)
        values = np.array([2 * L - 1, (4 * L + 1) / 3, (2 * L + 2) / 3])
        # Use all four masses including the negative first one.
        mass = np.r_[-4 * L, values]
        Al = np.sum(target**2 / mass)
        minus_All = np.sum(target**3 / mass**2)
        gamma = coeff[0] / Al
        if probe:
            return np.r_[ivp.y[16::4, -1] + 0.5, gamma - np.sqrt(2)]
        assert residual < 1.0e-7 and max(axis_error, mass_error) < 1.0e-8
        # h-tangent with stationary length. The dilation -2(2+sigma X')
        # supplies left slope derivative -1 and has total variation -2*mass.
        raw = np.einsum("ik,ijk->ij", dC, X[:, 1:])
        incoming, _, rank, _ = np.linalg.lstsq(raw, 2 * mass, rcond=None)
        assert rank == 3 and np.linalg.norm(raw @ incoming - 2 * mass) < 1.0e-7
        assert abs(target[1:] @ incoming) < 1.0e-7
        xi = np.einsum("ijk,j->ik", X[:, 1:], incoming)
        xi -= 2 * (2 + nodes * ivp.sol(nodes)[16::4])
        tilt = np.sum(dC * Z * xi**2)
        cross = np.sum(dC * Z**2 * xi)
        m = (2 - 1 / L) / 6
        minus_Ahh = 4 / (3 * L**2) * (m**-2 + (1 - m) ** -2)
        assert abs(cross) < 1.0e-5
        return L, gamma, I, I - gamma * minus_All, tilt - gamma * minus_Ahh, residual

    print("Symmetric numerical profiles (floating point only)")
    print(
        "profile          length        gamma        cubic    length margin   tilt margin    residual"
    )
    for key, profile in profiles.items():
        if key.startswith("n1_") and key != "n1_0":
            length, gamma, cubic, margin, angle, residual = integrate(profile)
            print(
                f"{key:12} {length:10.6f} {gamma:12.6g} {cubic:12.5g}"
                f" {margin:14.5g} {angle:13.5g} {residual:11.2g}"
            )

    # Re-solve on the negative-amplitude branch with the multiplier fixed.
    from scipy.optimize import least_squares

    seed = profiles["n1_-0.6"]
    start = np.log([sum(seed["G"]), sum(seed["P"]), seed["K"]])

    def profile_at(x):
        g, p, k = np.exp(x)
        return {"G": [g], "P": [p], "K": k}

    fit = least_squares(
        lambda x: integrate(profile_at(x), probe=True),
        start,
        diff_step=3e-7,
        xtol=1e-13,
        ftol=1e-13,
        gtol=1e-13,
        max_nfev=40,
    )
    assert fit.success and np.linalg.norm(fit.fun) < 1e-8
    result = integrate(profile_at(fit.x))
    print("Target sqrt(2): g,P,K =", *np.exp(fit.x))
    print("length, gamma, cubic, two margins, residual =", *result)
    assert abs(result[1] - np.sqrt(2)) < 1.0e-8 and result[3] > 0 > result[4]

    # Directly re-solve the nonlinear equations at nearby length and tilt.
    # Compare central differences of the objective with the two integrals.
    def solve_near(L, h):
        x = fit.x.copy()
        for _ in range(10):
            F, J, axis = integrate(profile_at(x), requested=(L, h))
            if np.linalg.norm(F) < 1e-12 and axis < 1e-12:
                break
            x -= np.linalg.lstsq(J, F, rcond=None)[0]
        else:
            raise AssertionError((F, axis))
        m, q = (2 - 1 / L) / 6, (1 - 2 * h) / (2 * L)
        kerr = 8 * m * (m * m - q * q) * (1 - 2 * m) * ((1 - m) ** 2 - q * q)
        return 2 / 3 * (x[2] - np.sqrt(2) * np.log(kerr))

    length = result[0]
    h = 0.5
    at = solve_near(length, h)
    for step in (2.0e-4, 1.0e-4):
        entries = []
        for dL, dh in ((step, 0.0), (0.0, step)):
            plus = solve_near(length + dL, h + dh)
            minus = solve_near(length - dL, h - dh)
            assert min(plus, minus) > at if dh else max(plus, minus) < at
            entries.append((2 * at - plus - minus) / step**2)
        print(f"Negative second differences at step {step}:", *entries)
        assert np.allclose(entries, result[3:5], rtol=1e-4, atol=1.0e-5)


if __name__ == "__main__":
    check()
    examples()
