"""Check the Lean polynomial inputs against the Kerr coordinate computation.

This is an independent transcription check, outside the Lean kernel.  It never
writes Lean code or invokes the perturbation solver.
"""

from functools import lru_cache
from itertools import product
from pathlib import Path
import re
import sympy as S

import reduce as red
from coeffs import data
from junction import drop, terms

LEAN = Path(__file__).resolve().parents[3] / "lean"
mu = S.Symbol("mu")
w = red.lam
idx = range(4)


def at_match(f):
    return f.subs(red.y, 1).applyfunc(S.cancel)


def angular_matrix(coeff):
    """Tensor in the coordinate basis (tau, psi, mu, phi), including overall x."""
    y, x, d = red.y, red.x, red.D
    v = 1 - mu**2
    scalar = (3 * mu**2 - 1) / 2
    g = 3 * mu
    shear = S.Rational(3, 2)
    L = S.eye(4)
    L[0, 0] = y / x
    L[1, 0] = (x * x - red.s**2) / d
    L[1, 3] = mu / 2
    if coeff is None:
        H = S.diag(-red.A, red.b, 1 / (4 * v), v / 4)
    else:
        a, b, c, e, f, h, j, k, l, m = coeff
        H = S.Matrix(
            [
                [a * scalar, b * scalar, g * c, v * g * e],
                [b * scalar, f * scalar, g * h, v * g * j],
                [g * c, g * h, k * scalar / v + shear * l, v * shear * m],
                [
                    v * g * e,
                    v * g * j,
                    v * shear * m,
                    v * k * scalar - v * v * shear * l,
                ],
            ]
        )
    return x * L.T * H * L


def full_constraints():
    """Linearized Codazzi rows and 2 N² times the linearized Gauss constraint.

    Both Q and dQ/du are independent. All tensor derivatives are on the
    radial slice, in the coordinate basis. Only the perturbation carries
    the neutral exponential exp(w*tau).
    """
    g = angular_matrix(None)
    H = angular_matrix(red.q)
    U = at_match(g).inv() * at_match(red.y * g.diff(red.y))
    inv = at_match(g).inv()
    dU = inv * (
        at_match(red.y * H.diff(red.y) + angular_matrix(red.p)) - at_match(H) * U
    )
    g, H = at_match(g), at_match(H)

    def d(j, f, mode=True):
        if j == 0 and mode:
            return w * f
        if j == 2:
            return f.diff(mu)
        return S.Integer(0)

    @lru_cache(None)
    def ch(i, j, k):
        return S.cancel(
            sum(
                inv[i, r]
                * (d(j, g[r, k], False) + d(k, g[r, j], False) - d(r, g[j, k], False))
                for r in idx
            )
            / 2
        )

    @lru_cache(None)
    def dc(i, j, k):
        return S.cancel(
            sum(
                inv[i, r]
                * (
                    d(j, H[r, k])
                    + d(k, H[r, j])
                    - d(r, H[j, k])
                    - 2 * sum(H[r, l] * ch(l, j, k) for l in idx)
                )
                for r in idx
            )
            / 2
        )

    def ric(i, j):
        return sum(
            d(k, ch(k, i, j), False)
            - d(j, ch(k, i, k), False)
            + sum(ch(k, k, l) * ch(l, i, j) - ch(k, j, l) * ch(l, i, k) for l in idx)
            for k in idx
        )

    def dric(i, j):
        return sum(
            d(k, dc(k, i, j))
            - d(j, dc(k, i, k))
            + sum(
                ch(k, k, l) * dc(l, i, j)
                + dc(k, k, l) * ch(l, i, j)
                - ch(k, j, l) * dc(l, i, k)
                - dc(k, j, l) * ch(l, i, k)
                for l in idx
            )
            for k in idx
        )

    def codazzi(i):
        return (
            sum(d(j, dU[j, i]) for j in idx)
            - d(i, dU.trace())
            + sum(
                ch(j, j, k) * dU[k, i]
                + dc(j, j, k) * U[k, i]
                - ch(k, j, i) * dU[j, k]
                - dc(k, j, i) * U[j, k]
                for j, k in product(idx, repeat=2)
            )
        )

    dR = (inv * (S.Matrix(4, 4, dric) - H * inv * S.Matrix(4, 4, ric))).trace()
    ham = 2 * red.N2.subs(red.y, 1) * dR + (U * dU).trace() - U.trace() * dU.trace()
    rows = S.Matrix([codazzi(i) for i in idx] + [ham])
    return rows.subs(mu, S.Rational(1, 2)).jacobian(red.q + red.p).applyfunc(S.expand)


def literal(source, name):
    """Read only the numerical-polynomial matrix literal in the Lean file."""
    text = (LEAN / source).read_text()
    match = re.search(
        r"^def " + name + r" \(w : ℝ\).*? :=\s*!!\[([^\]]+)\]", text, re.MULTILINE
    )
    if match is None:
        raise ValueError(f"Unable to read {source} {name}")
    body = match.group(1)
    if not re.fullmatch(r"[\s0-9w^+*/;,-]+", body):
        raise ValueError(f"Unexpected symbol in {source} {name}")
    rows = [
        [S.sympify(term.strip(), locals={"w": w}) for term in row.split(",")]
        for row in body.split(";")
    ]
    return S.Matrix(rows)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    g, f = red.matching()
    tt = red.intrinsic()[1]
    c = full_constraints()
    assert g == S.Matrix(
        20, 5, [sum(S.Rational(n, d) * w**k for k, n, d in line) for line in terms]
    )
    assert tt == S.Matrix(
        5,
        10,
        [sum(S.Rational(n, d) * w**k for _, k, n, d in line) for line in data[201:]],
    )
    assert f == c[:, 10:]
    assert (c * g).applyfunc(S.expand) == S.zeros(5)
    print(
        "Symbolic Codazzi and Hamiltonian variations agree with the constraint pivot and kill the gauge jet."
    )
    for name, source, expected in [
        ("gauge", "EvansJunction.lean", g),
        ("constraints", "EvansJunction.lean", f),
        ("tt", "EvansJunction.lean", tt),
        ("constraintValues", "EvansConstraints.lean", c[:, :10]),
    ]:
        matrix = literal(source, name)
        assert matrix == expected, (name, matrix - expected)
        print(name, matrix.shape, "exact at symbolic frequency")
    for name, expected in [
        ("drop", drop),
        ("keep", tuple(i for i in range(10) if i not in drop)),
        ("gaugeRows", (0, 2, 5, 6, 9)),
        ("ttPivot", (0, 2, 5, 8, 9)),
        ("ttFree", (1, 3, 4, 6, 7)),
    ]:
        text = (LEAN / "EvansJunction.lean").read_text()
        found = re.search(
            r"^def " + name + r" .*? := !\[([^\]]+)\]", text, re.MULTILINE
        )
        assert found and tuple(map(int, found.group(1).split(","))) == expected
    print("Pivot, retained, and free index lists agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
