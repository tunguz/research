"""Exclude the residual single-axis formulas over characteristic zero."""

import sympy as sp

from scripts.pressure import PRESSURE
from scripts.onsager_reversal import ONE, RING, ZERO, a, i, row_trace


def verify(has_turn_trace):
    """Normalize either the Z or the X coefficient of the off-diagonal."""
    A, I, X, W = sp.symbols("A I X W")
    rows = {}
    b, k = (ONE, i) if has_turn_trace else (ZERO, ONE)
    for n, t in row_trace(12).items():
        if n < 4:
            continue
        scaled = RING.from_dict(
            {m: int(v) << (n - m[2] - m[6] - m[7]) for m, v in t.to_dict().items()}
        )
        value = scaled.compose(1 + a, b, a - 1, a, ZERO, a * b, a * a - 1, 2 * a * b + k)
        terms = value // (1 << (n + 1))
        if terms * (1 << (n + 1)) != value:
            raise ArithmeticError("non-integral row")
        rows[n] = sum(int(v) * A ** int(m[0]) * I ** int(m[7]) for m, v in terms.to_dict().items())
    equations = [1 - W * rows[4]]
    for n in range(6, 13, 2):
        ratio = sp.Rational(n, 12) * PRESSURE[n // 2]
        equations.append(rows[n] - ratio * rows[4] * X ** (n // 2 - 2))
    basis = sp.groebner(equations, I, A, X, W, order="grevlex", domain=sp.QQ)
    if list(basis) != [1]:
        raise ArithmeticError("expected the unit ideal")


if __name__ == "__main__":
    verify(True)
    verify(False)
    print("Excluded both residual formulas through order twelve")
