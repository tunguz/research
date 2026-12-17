"""Exact checks for hessian_tilt.md. Add --example with hessian_census loaded."""

import argparse

import sympy as sp


def exact():
    h, r, m, g, R, c = sp.symbols("h r m g R c", positive=True)
    f = -sp.log(h * (1 - h))
    assert sp.cancel(f.diff(h) * h * (1 - h) - (2 * h - 1)) == 0
    assert sp.cancel(f.diff(h, 2) - 1 / h**2 - 1 / (1 - h) ** 2) == 0
    phi = f.subs(h, 1 / (1 + sp.exp(-r)))
    assert sp.simplify(phi.diff(r) - (sp.exp(r) - 1) / (sp.exp(r) + 1)) == 0
    assert sp.simplify(phi.diff(r, 2) - 2 * sp.exp(r) / (1 + sp.exp(r)) ** 2) == 0
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    d2 = 4 * sp.pi**2 * (3 * m - 1) / (25 - 35 * m)
    assert sp.simplify(d2.diff(m) / (2 * d2 * K.diff(m))).subs(
        m, sp.Rational(1, 2)
    ) == -sp.Rational(32, 3)
    leading = 2 - g * (2 * R + 1) / (R + 1) - c
    assert sp.cancel(leading - (2 - g - c) + g * R / (1 + R)) == 0
    assert (2 - sp.sqrt(2) - 1).is_negative
    # Below the critical tilt, R = exp(u)/b(rho) has an interior optimum.
    p, q = 2 - g - c, 2 * g + c - 2
    assert sp.cancel(leading.subs(R, p / q)) == 0
    assert sp.cancel((R * leading.diff(R)).subs(R, p / q) + p * q / g) == 0
    rho = sp.Symbol("rho", real=True)
    reduced = -q * sp.log(3 + rho) + (g + c - 1) * sp.log(1 - rho**2)
    poly = c * rho**2 + 6 * (g + c - 1) * rho + q
    assert sp.cancel((3 + rho) * (1 - rho**2) * reduced.diff(rho) + poly) == 0
    assert sp.expand(poly.subs(rho, -1) + 4 * (g + c - 1)) == 0
    assert sp.expand(poly.diff(rho).subs(rho, -1) - 6 * (g - 1) - 4 * c) == 0
    # Central derivative with s=1/length and z=tanh^2(r/2).
    s, u = sp.symbols("s u", positive=True)
    z = u**2
    M = (2 - s) / 6
    P = 8 * M * (M**2 - s**2 * z / 4) * (1 - 2 * M) * ((1 - M) ** 2 - s**2 * z / 4)
    phi_r = -g * P.diff(u) / P * (1 - u**2) / 2 + c * u
    coeff = c + g * s**2 * (1 - z) / 4 * (
        1 / (M**2 - s**2 * z / 4) + 1 / ((1 - M) ** 2 - s**2 * z / 4)
    )
    assert sp.cancel(phi_r - u * coeff) == 0
    assert sp.cancel(phi_r.diff(u).subs(u, 0) - coeff.subs(u, 0)) == 0
    print("Exact tilt, vertex and central derivative checks passed.")


def example():
    import numpy as np
    import hessian_census as census

    x = np.array(
        [
            -3.925567606371346,
            -7.059414476835416,
            -8.640522305580399,
            -1.2468742247131366,
            -9.962208828455637,
            14.215205397538908,
        ]
    )
    err, jac, _, dF, meta, dm = census.proj(x)
    length, h, order = meta
    T = census.tangent(jac)
    coords = np.array([[0, 0, 0, 0, 1, 0], dm[1] / (h * (1 - h))]) @ T
    inv = T @ np.linalg.inv(coords)
    old = dF @ inv
    new = (dF + 2 / 3 * (2 * h - 1) / (h * (1 - h)) * dm[1]) @ inv
    print("Local floating-point diagnostic at the order-four candidate")
    print("length, h, order =", length, h, order)
    print(
        "max mismatch, chart singular values =", max(abs(err)), np.linalg.svd(coords)[1]
    )
    print("original gradient and modified gradient in log K,r =", old, new)
    assert order == 4 and max(abs(err)) < 1e-8 and max(abs(old)) < 1e-6
    assert np.linalg.svd(coords)[1][-1] > 0.1 and new[1] > 0.66
    assert np.allclose(new - old, [0, 2 / 3 * (2 * h - 1)], atol=1e-7)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", action="store_true")
    args = parser.parse_args()
    exact()
    if args.example:
        example()
