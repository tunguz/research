"""Audit the Lean velocity and configuration tables against the radial solver.

This symbolic check is separate from the kernel proofs of both table identities.
Read only integer constants, arithmetic operations and explicitly named
variables. All identities are polynomial or rational identities in y and w.
"""

import ast
from pathlib import Path
import re

import sympy as S

import reduce as red
from coeffs import data

LEAN = Path(__file__).resolve().parents[3] / "lean"


def expr(text, names):
    def parse(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return S.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -parse(node.operand)
        if isinstance(node, ast.BinOp):
            a, b = parse(node.left), parse(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div):
                return a / b
            if isinstance(node.op, ast.Pow) and b in range(10):
                return a**b
        raise ValueError(f"Unsupported Lean arithmetic in {text}")

    text = " ".join(text.split()).replace("^", "**")
    text = re.sub(r"\b([XAZ]) y\b", r"\1", text)
    text = re.sub(r"\b([pq]) ([0-9])\b", r"\1\2", text)
    return parse(ast.parse(text, mode="eval").body)


def check():
    y, w = S.symbols("y w")
    p = S.symbols("p:10")
    names = dict(y=y, **{str(v): v for v in p})
    kerr = (LEAN / "EvansEinsteinKerr.lean").read_text()
    for name in "XAZ":
        match = re.search(r"^def " + name + r" \(y : ℝ\) := (.*)$", kerr, re.M)
        if match is None:
            raise ValueError(f"Missing denominator factor {name}")
        names[name] = expr(match[1], names)
    source = (LEAN / "EvansEinsteinVelocity.lean").read_text()
    table = re.search(
        r"^def velocityTable \(y : ℝ\) \(p : Components\) : Components :=\s*!\[([^\]]+)\]",
        source,
        re.M,
    )
    if table is None:
        raise ValueError("Missing velocity table")
    V, offset = S.linear_eq_to_matrix([expr(row, names) for row in table[1].split(",")], p)
    if V.shape != (10, 10) or offset != S.zeros(10, 1):
        raise ValueError("Wrong velocity table dimensions or a nonzero offset")

    def polynomial(i):
        return sum(S.Rational(c, d) * y**n * w**m for n, m, c, d in data[i])

    den = polynomial(0)
    expected = y**2 * names["X"] ** 5 * names["A"] ** 2 * names["Z"] ** 4
    if S.expand(den - expected) != 0:
        raise ValueError("Unexpected radial denominator")
    for i in range(10):
        for j in range(10):
            if S.cancel(V[i, j] * den - polynomial(1 + 20*i + 10 + j)) != 0:
                raise ValueError(f"Velocity mismatch at row {i}, column {j}")
    print("Primitive radial denominator and all 100 velocity coefficients agree at symbolic y,w.")

    source = (LEAN / "EvansEinsteinConfiguration.lean").read_text()
    q = red.q
    names.update({str(v): v for v in q})
    names["w"] = w

    def read_table(name):
        table = re.search(
            r"^def " + name + r" [^:]+.*? :=\s*!\[([^\]]+)\]", source, re.M
        )
        if table is None:
            raise ValueError(f"Cannot read {name}")
        matrix, offset = S.linear_eq_to_matrix(
            [expr(row, names) for row in table[1].split(",")], q
        )
        if matrix.shape != (10, 10) or offset != S.zeros(10, 1):
            raise ValueError(f"Wrong dimensions or nonzero offset for {name}")
        return matrix

    C = read_table("configurationTable")
    for i in range(10):
        for j in range(10):
            if S.cancel(C[i, j] * den - polynomial(1 + 20*i + j)) != 0:
                raise ValueError(f"Configuration mismatch at row {i}, column {j}")
    print("All 100 configuration coefficients agree at symbolic y,w.")
    # Check the specialization of the angular expression as well as its
    # individual entries. The normalized Ricci amplitudes carry a 1/x factor.
    normalized = " ".join(source.split())
    if (
        "(5/X y) • mat (angular (19*Z y/(70*X y*A y)) (Z y/(5*(X y)^2)) "
        "(5*(X y)^2/Z y) (w*X y/(5*y)) q)"
    ) not in normalized:
        raise ValueError("Unexpected intrinsic Ricci normalization")
    X, A, Z = (names[s] for s in "XAZ")
    for actual, expected in [
        (5/X, 1/red.x),
        (19*Z/(70*X*A), 1/red.A),
        (Z/(5*X**2), red.b),
        (5*X**2/Z, 1/red.b),
        (red.lam*X/(5*y), red.lam*red.x/red.y),
    ]:
        if S.cancel(actual - expected) != 0:
            raise ValueError("Intrinsic specialization mismatch")
    names.update(d=1/red.A, b=red.b, c=1/red.b, z=red.lam*red.x/red.y)
    angular = red.mat(read_table("angular") * S.Matrix(q))
    observed, _ = red.intrinsic()
    if any(S.cancel(x) != 0 for x in angular - observed):
        raise ValueError("Intrinsic angular Ricci projection mismatch")
    print("Angular variation agrees with the coordinate Ricci projection.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
