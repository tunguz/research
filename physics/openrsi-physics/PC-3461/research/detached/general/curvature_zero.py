"""Local algebra and rational barriers for curvature_zero.md, outside Lean."""

import sys
from pathlib import Path

from sympy import Matrix, Rational as Q, diff, factor, log, symbols


def coordinates():
    p, D, m, a, b, u, v = symbols("p D m a b u v", positive=True)
    gd, pd = 1 - 2 * m, (1 - m) ** 2
    K = 8 * m**3 * pd * gd
    Dd = factor(K / (2 * gd * pd))
    assert Dd == 4 * m**3
    x = -log(4 * p * D**2)
    h = -log(p) / 2
    M = Matrix([x, h]).jacobian([p, D]) * Matrix.diag(p, D)
    assert M == Matrix([[-1, -2], [-Q(1, 2), 0]])
    assert M.det() == -1
    assert (Matrix([D - 2 * p]).jacobian([p, D]) * Matrix.diag(p, D) * M.inv())[
        0, 1
    ].subs({p: Q(1, 4), D: Q(1, 2)}) == Q(3, 2)
    assert Q(1, 3) + Q(11, 18) < 1
    A, rho = a * u + b * v, (a * u - b * v) / (a * u + b * v)
    assert factor(A * diff(rho, u) - a * (1 - rho)) == 0
    assert factor(A * diff(rho, v) + b * (1 + rho)) == 0
    assert factor(A**2 * (1 - rho**2) - 4 * a * b * u * v) == 0
    print("PASS double-end and two-small-jet coordinate identities")


def fast_cone():
    # Reuse the original exact eigenbasis, polynomial vector field and
    # rational bounds for coefficients in Q(sqrt(5)).
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
    import verify_face_identities as f

    f.box = [Q(1, 16), Q(1, 512), Q(1, 256), Q(1, 512)]
    f.cone = [Q(1, 4), Q(1, 16), Q(1, 16), 1]
    limits = [Q(6, 10000), Q(11, 10000), Q(2, 10000)]
    assert f.bound(f.new[3] - 1) < Q(3, 100)
    assert f.bound(f.s.simplify(f.G.subs(f.at) - 1 - f.u)) < Q(3, 1000)
    assert all(f.bound(y) < c for y, c in zip(f.F[:3], limits))
    assert all(f.deriv(y) < Q(1, 32) for y in f.F)
    lower_nu, upper_nu = Q(618, 1000), Q(619, 1000)
    assert (1 + 2 * lower_nu) ** 2 < 5 < (1 + 2 * upper_nu) ** 2
    assert all(a < b for a, b in zip(limits[1:], f.box[1:3]))
    for decay, scale in zip([upper_nu, -1 - lower_nu, -1], f.cone[:3]):
        assert decay * scale + Q(1, 32) < Q(31, 32) * scale
    # On the L exit remove the time direction by multiplying by L'.
    speed = Q(103, 100) * f.box[3]
    u_min = lower_nu / 64 - limits[0] - speed / 4
    v_max = (1 + upper_nu) * f.box[1] + limits[1] + speed / 16
    w_max = f.box[2] + limits[2] + speed / 16
    assert u_min > Q(85, 10000)
    assert max(v_max, w_max) < Q(46, 10000) < Q(5, 8) * u_min
    print("PASS invariant block, fast cone and tangent projection on the exit")


def angular_direction():
    """Check the extra angular variable in curvature_transverse.md."""
    R, p, L, H, J = symbols("R p L H J")
    Z = (p * p + p * H + H * H) / 3
    G = (4 - L - J + 4 * R * p - 2 * Z) / 6
    state = Matrix([R, p, L, H, J])
    field = Matrix(
        [(3 * G - 1) / 2 - R**2, R * p - Z, L * H, 1 - L + J / 2 - R * H, -J * (p + H)]
    )

    def along(expr):
        return factor(sum(diff(expr, y) * dy for y, dy in zip(state, field)))

    assert factor(along(G) - G * (p - H) / 3) == 0
    assert along(G**3 * L**2 * J) == 0
    w = R - Q(1, 2) - p / 3 + (L - 1 - 2 * H) / 12
    assert diff(along(w), J) == -Q(1, 3)
    G, F, C, W, q, T = symbols("G F C W q T")
    press = 2 * (1 - G) + T * F + q * (C - F**2)
    jac = Matrix([press]).jacobian([G, F, C, q, T])
    dx = jac * Matrix([G * F, C - F**2, W - C * F, T, 6 * G - 2])
    assert (
        factor(
            dx[0]
            - ((4 * G - 2) * F + 2 * T * (C - F**2) + q * (W - 3 * C * F + 2 * F**3))
        )
        == 0
    )
    radius = Q(51, 1000)
    growth = Q(1, 2) - 2 * Q(27, 10) * radius
    assert growth > Q(22, 100)
    assert max(
        -1 + 12 * radius + Q(1, 24),
        -Q(1, 4) + 5 * radius + Q(1, 16),
        Q(204, 100) * radius,
    ) < Q(22, 100)
    print("PASS angular equation, first integral, axis conversion and cone margins")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    coordinates()
    fast_cone()
    angular_direction()
