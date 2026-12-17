"""Replay the unbounded-duration A+ estimates. See ends_vertex.md."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import sympy as sp

q = sp.Rational


def estimates():
    nu = (sp.sqrt(5) - 1) / 2
    c = 3 / (2 * (2 + nu))
    m = sp.Matrix(
        [
            [c, nu, 0, q(1, 4)],
            [q(3, 2), 2 * nu - 1, 1, q(7, 8)],
            [0, 0, 0, 1],
            [-c / (1 + nu), 1, 1, -q(5, 8)],
        ]
    ).applyfunc(sp.radsimp)
    inv = m.inv().applyfunc(lambda t: sp.radsimp(sp.simplify(t)))
    x = sp.Matrix(sp.symbols("u v w L"))
    r, p, ell, h = sp.Matrix([1, 1, 0, 1]) + m * x
    z = (p * p + p * h + h * h) / 3
    f = sp.Matrix(
        [
            q(1, 2) - r * r + r * p - ell / 4 - z / 2,
            r * p - z,
            ell * h,
            1 - ell - r * h,
        ]
    )
    a = sp.diag(nu, -1 - nu, -1, 1)
    rem = (inv * f - h * a * x).applyfunc(sp.expand)
    assert rem[3] == 0
    radii = (q(".023"), q(".0035"), q(".0035"), q(1, 1024))

    def size(t):
        return sum(
            abs(coeff) * sp.prod(d**k for d, k in zip(radii, powers))
            for powers, coeff in sp.Poly(t, *x).terms()
        )

    def grad(t):
        return sum(size(t.diff(j)) for j in x[:3])

    hmin = 1 - size(h - 1)
    assert hmin > q(".98") and size(r - h) < q(".04") * hmin
    for t, lim in zip([r - h, *rem[:3]], map(q, ["2.5", ".06", ".06", ".06"])):
        assert grad(t) * hmin + size(t) * grad(h) < lim * hmin**2
    for j, t in enumerate(rem[:3]):
        assert size(t) < q(".0003") * hmin
        bound = q(".015" if j == 0 else ".006")
        assert abs(a[j, j]) * radii[j] + q(".0003") < bound
    assert q(".06") / nu + q(".21") < q(".31")
    assert (q(".21") / nu * q(".007") + q(".0064")) < q(".02") * (
        1 - q(".06") * (1 + 1 / nu)
    )
    print("PASS uniform log-L flow and variational bounds", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    estimates()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "verify"
        run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-ffp-contract=off",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                str(exe),
            ],
            check=True,
        )
        run([exe], check=True)
