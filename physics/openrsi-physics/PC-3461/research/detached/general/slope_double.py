"""Exact algebra checks for slope_double.md. The analytic estimates are separate."""

import sympy as sp


def same(lhs, rhs):
    assert sp.factor(lhs - rhs) == 0, (lhs, rhs)


def main():
    if not __debug__:
        raise RuntimeError("Use assertions")
    x = sp.symbols("x", positive=True)
    R = sp.Rational
    N = 3 * 2**22
    alpha, beta, c = R(197, 100), R(5, 8), 4
    assert 2 - R(3, 120) > alpha
    assert 120**8 * (1 + c * N) ** 5 < (2**23 - 1) ** 8
    margin = (
        beta
        * c
        * ((1 + 2 * alpha * x) * (1 + c * x) + (beta - 1) * c * x * (1 + alpha * x))
        - 2 * (1 + c * x) ** 2
    )
    assert all(i >= 0 for i in sp.Poly(margin, x).all_coeffs())
    assert sum(R(3, 2) ** j / sp.factorial(j) for j in range(5)) > 4
    assert 36 < R(9, 2) ** 2 * alpha
    assert 8 + 1 / (1 + alpha) < 9
    assert 6 + 3 * R(27, 4) + R(27, 4) ** 2 / 120 < R(26, 5) ** 2
    assert R(21, 16) ** 5 * R(16, 5) ** 16 < R(32, 100) ** 16 * 120**8
    assert R(1, 4) + 1 / (2 * alpha) + R(26, 5) * R(32, 100) / sp.sqrt(alpha) < R(9, 5)
    # exp(9/5) < 7 by the Taylor sum and a geometric tail.
    assert (
        sum(R(9, 5) ** j / sp.factorial(j) for j in range(6))
        + 2 * R(9, 5) ** 6 / sp.factorial(6)
    ) < 7
    assert 14 * N**2 < 15 * (N**2 - 1)
    assert 3 / R(99, 100) ** 3 / 60**2 < R(1, 1000)
    assert R(99, 100) ** 3 * (R(19, 10) - R(3, 2000)) > R(3, 2)
    g, P, D, S, K = sp.symbols("g P D S K", positive=True)
    coords = sp.Matrix([-sp.log(4 * P * D**2), -sp.log(P) / 2, sp.log(2 * g * P * D)])
    X = coords.diff(P) + 2 * (1 - g) * coords.diff(D)
    same(-X[0].subs({g: 0, P: sp.Rational(1, 4), D: sp.Rational(1, 2)}), 12)
    root = 4 - sp.sqrt(8)
    trial = x - x**2 + x**3 / 8
    same(trial.subs(x, root), 0)
    assert trial.diff(x).subs(x, root).simplify() < 0
    axes = 2 * (1 - g) * (P - g) - K / (2 * g * P) - S
    half = sp.Rational(1, 2)
    face = {g: half, P: half, K: 0}
    normal = [
        ((6 * g - 2) * sp.log(g**2 * P).diff(z) + K.diff(z) / (g * P**2))
        for z in (g, S, K, P)
    ]
    for z, comp, expect in zip((g, S, K), normal[:3], (6, 2, 12)):
        same((comp - normal[3] * axes.diff(z) / axes.diff(P)).subs(face), expect)
    raw = 2 * g * P * (2 * (1 - g) * (P - g) - S)
    pd, dd = (1 + g) ** 2 / 4, (1 - g) ** 3 / 2
    kd = raw.subs({P: pd, S: 0})
    same(kd, 2 * g * pd * dd)
    m = (1 - g) / 2
    same(kd, 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m))
    dudk = sp.log(g**2 * pd).diff(g) / kd.diff(g)
    det = 1 - raw.diff(P).subs({P: pd, S: 0}) * pd * dudk
    same(det, -(g + 1) * (g + 3) / ((g - 1) * (3 * g - 1)))
    same(
        raw.diff(S).subs(P, pd) / det,
        g * (g - 1) * (g + 1) * (3 * g - 1) / (2 * (g + 3)),
    )
    ph = 2 * g * (1 - g)
    same(raw.subs({P: ph, S: 0}), 8 * g**3 * (1 - g) ** 2 * (1 - 2 * g))
    kp = raw.diff(P).subs({P: ph, S: 0})
    ks = raw.diff(S).subs(P, ph)
    ps = -ks / (kp + (6 * g - 2) * g * ph)
    same(ps, 1 / (2 - g))
    same(kp * ps + ks, -g * ph * (6 * g - 2) / (2 - g))
    print(
        "Large-warp estimate, corner normals, trial root and angular responses verified."
    )


if __name__ == "__main__":
    main()
