"""Compare the Lean horizon operators and their diagonal scaling with the solver.

This exact transcription audit runs outside Lean. It reads the two literal
vectors and the definitions assembling L and M₁, without generating any code.
Run exact.py separately to verify coeffs.py against the coordinate reduction.
"""

import ast
import operator
from pathlib import Path
import re

import sympy as S

from coeffs import data
from reduce import alpha2, beta_ratio

LEAN = Path(__file__).resolve().parents[3] / "lean"
k = S.Symbol("k", positive=True)
q, p = S.symbols("q:10"), S.symbols("p:10")
OPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Div: operator.truediv,
}


def expression(text, names):
    """Read only integer arithmetic and the named real variables."""

    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return S.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        if isinstance(node, ast.BinOp) and type(node.op) in OPS:
            return OPS[type(node.op)](read(node.left), read(node.right))
        raise ValueError(f"Unsupported coefficient {text!r}")

    text = re.sub(r"\b([qp])\s+([0-9])\b", r"\1\2", " ".join(text.split()))
    return read(ast.parse(text, mode="eval").body)


def lean_matrices(leading, jet):
    """Match the complete function bodies up to whitespace."""
    first = re.search(
        r"^def A \(q : Ten\) : Ten :=\s*!\[([^\]]+)\]\s*"
        r"def L : Jet →ₗ\[ℝ\] Jet where\s*toFun z := \(z\.2, A z\.1\)\s*map_add'",
        leading,
        re.M,
    )
    second = re.search(
        r"^def lower \(k : ℝ\) \(q p : Ten\) : Ten :=\s*"
        r"let r := Real\.sqrt (\d+)\s*!\[([^\]]+)\]\s*"
        r"def M₁ \(k : ℝ\) : Jet →ₗ\[ℝ\] Jet where\s*"
        r"toFun z := \(z\.2 - \(([^()]+)\) • z\.1, lower k z\.1 z\.2\)\s*map_add'",
        jet,
        re.M,
    )
    if first is None or second is None:
        raise ValueError("Unexpected format in Lean horizon definitions")
    names = {str(x): x for x in q + p}
    lower = dict(names, k=k, r=S.sqrt(int(second[1])))
    a = [expression(term, names) for term in first[1].split(",")]
    b = [expression(term, lower) for term in second[2].split(",")]
    beta = expression(second[3], {"k": k})
    vectors = [list(p) + a, [v - beta * u for u, v in zip(q, p)] + b]
    # Reject any constant or nonlinear part, even if its Jacobian fits.
    return [S.linear_eq_to_matrix(v, q + p) for v in vectors]


def radial_matrices():
    """First two jets of the transformed ODE, as in exact.endpoints()."""
    lam = k / S.sqrt(alpha2)

    def coeff(line, i):
        return sum(S.Rational(c, d) * lam**m for n, m, c, d in line if n == i)

    d0, d1 = (coeff(data[0], n) for n in (2, 3))
    a0, a1, a2 = [
        S.Matrix(10, 20, [coeff(line, n) for line in data[1:201]]) for n in (0, 1, 2)
    ]
    if a0[:, 10:] != S.zeros(10) or a1[:, 10:] != S.zeros(10):
        raise ValueError("Unexpected pole in radial derivative coefficient")
    C0 = a0[:, :10] / d0
    C1 = (a1[:, :10] - d1 * C0) / d0
    B0 = a2[:, 10:] / d0
    I, O = S.eye(10), S.zeros(10)
    L = O.row_join(I).col_join((C0 / k**2).row_join(O))
    M1 = O.row_join(I).col_join((C1 / k - C0 / k**2).row_join(B0 + I))
    return L, M1 - k * beta_ratio * S.eye(20)


def check():
    lean = lean_matrices(
        *(
            (LEAN / name).read_text(encoding="utf-8")
            for name in ("EvansHorizon.lean", "EvansHorizonJet.lean")
        )
    )
    for name, (given, offsets), expected in zip(("L", "M₁"), lean, radial_matrices()):
        if offsets != S.zeros(20, 1):
            raise ValueError(f"{name} has a nonzero offset or unexpected dimensions")
        differences = (given - expected).applyfunc(S.expand).todok()
        if differences:
            raise ValueError(f"{name} transcription differences: {differences}")
        print(f"{name}: all 400 entries agree at symbolic k, including exact radicals.")

    # The constant diagonal of the actual Arb change of basis is dyadic.
    # Its entries have no dependence on the supplied frequency.
    from evans import R, system

    match = re.search(
        r"^def weights : Ten := !\[([^\]]+)\]",
        (LEAN / "EvansScale.lean").read_text(),
        re.M,
    )
    if match is None:
        raise ValueError("Missing horizon weights")
    weights = [expression(term, {}) for term in match[1].split(",")]
    if len(weights) != 10:
        raise ValueError("Unexpected horizon dimension")
    change = system(R(1), True)[2]
    for i, a in enumerate(weights * 2):
        for j in range(20):
            if not change[i, j] == (R(int(a.p)) / int(a.q) if i == j else 0):
                raise ValueError(f"Inconsistent scaling at entry {(i, j)}")
    print("All 400 entries of the diagonal change of basis agree exactly.")


if __name__ == "__main__":
    check()
