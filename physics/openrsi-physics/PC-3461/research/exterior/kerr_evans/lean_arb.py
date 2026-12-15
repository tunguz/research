"""Generate exact sparse C_j tables for Lean from the radial integer data.

Run without options to check the tables. The two normalized systems use
C_j = r^(j+1) (B_{j+1} - f_{j+1} B_0), after diagonal scaling and
normalization f_0 = 1. The horizon relation w² = 16900 k² / 2793 leaves
only four monomials. The ordinary polynomials at infinity use three.
"""

import argparse
from math import lcm
from pathlib import Path
import re
from unittest.mock import patch

import sympy as S

from coeffs import data

k, w = S.symbols("k w")
MONOMIALS = (S.Integer(1), 1 / k, k, w / k, w, w**2)
MAJORANTS = (10**6, 1017 * 10**6, 1000, 2461000, 2422, 6)
PATH = Path(__file__).resolve().parents[3] / "lean/EvansArbData.lean"


def system(inner):
    """Exact polynomial matrix and scalar denominator, before scaling."""
    beta = k * S.Rational(685, 2184)
    B = [S.zeros(20, 20) for _ in range(18)]
    f = [S.Integer(0)] * 18
    for r, line in enumerate(data[:201]):
        for n, m, c, d in line:
            v = S.Rational(c, d) * w**m
            if r == 0:
                if inner:
                    f[n - 2] += k * v
                    f[n - 1] += v
                    for i in range(10):
                        for j in (i, 10 + i):
                            B[n - 2][j, j] -= k**2 * v
                            B[n - 1][j, j] -= (beta + 1) * k * v
                            B[n][j, j] -= beta * v
                        B[n - 2][i, 10 + i] += k**2 * v
                        B[n - 1][i, 10 + i] += 2 * k * v
                        B[n][i, 10 + i] += v
                        B[n - 1][10 + i, 10 + i] += k * v
                else:
                    f[17 - n] += v
                    for i in range(10):
                        B[17 - n][i, i] -= 2 * v
                        B[17 - n][i, 10 + i] -= v
                        B[17 - n][10 + i, 10 + i] -= 2 * v
            else:
                i, j = divmod(r - 1, 20)
                if inner:
                    if j >= 10:
                        if n < 2:
                            raise ValueError("Unexpected derivative pole")
                        B[n - 1][10 + i, j] += k * v
                    B[n][10 + i, j] += v
                else:
                    B[17 - n][10 + i, j] -= v
    return f, B


def coefficients(inner):
    """Each row is a list of triples (column, monomial, signed rational)."""
    f, B = system(inner)
    a = [1, 2 if inner else 1, S.Rational(1, 2), S.Rational(1, 2)]
    weights = [S.Integer(1) * a[i] * a[j] for i in range(4) for j in range(i, 4)] * 2
    radius = S.Rational(1, 125000 if inner else 16)
    for d in range(1, 18):
        rows = [[] for _ in range(20)]
        for (i, j), v in sorted((B[d] - f[d] / f[0] * B[0]).todok().items()):
            p = (v * weights[j] / weights[i] / f[0]).expand()
            if inner:
                p = p.subs(w**2, S.Rational(16900, 2793) * k**2).expand()
            for m, c in p.as_coefficients_dict().items():
                if c:
                    rows[i].append((j, MONOMIALS.index(m), c * radius**d))
        yield list(map(sorted, rows))


def vec(entries):
    return "![" + ", ".join(map(str, entries)) + "]"


def degree(rows):
    den = lcm(*(int(c.q) for row in rows for _, _, c in row))
    exact = [[(j, m, int(c * den)) for j, m, c in row] for row in rows]
    maximum = max(sum(abs(n) * MAJORANTS[m] for _, m, n in row) for row in exact)
    cap = (maximum * 10**6 + den - 1) // den
    return exact, den, cap


def crosscheck(inner):
    """Run the original interval code's matrix construction symbolically.

    The patches temporarily give system() exact scalars and matrices. Its
    operations, including the normalization and similarity, stay unchanged.
    The comparison is an identity in w for every entry at every degree.
    """
    import evans

    def matrix(*args):
        return S.zeros(*args) if len(args) == 2 else S.Matrix(*args)

    with (
        patch.object(evans, "R", S.Integer),
        patch.object(evans, "M", matrix),
        patch.object(S.Rational, "sqrt", lambda x: S.sqrt(x), create=True),
    ):
        f, B, _, _ = evans.system(w, inner)
    K = w * S.sqrt(S.Rational(2793, 16900))
    radius = S.Rational(1, 125000 if inner else 16)
    values = [v.subs(k, K) for v in MONOMIALS]
    for j, rows in enumerate(coefficients(inner), 1):
        terms, denominator, _ = degree(rows)
        error = (B[j] - B[0] * f[j]) * radius**j
        for i, row in enumerate(terms):
            for col, index, num in row:
                error[i, col] -= S.Rational(num, denominator) * values[index]
        if error.applyfunc(S.expand).todok():
            raise ArithmeticError(("Matrix coefficient mismatch", inner, j))
    source = PATH.with_name("EvansArbFamily.lean").read_text()
    literal = re.search(r"def base : Fin 16 → ℕ :=\s*!\[([^\]]+)\]", source)
    a = [S.Integer(int(t)) for t in literal[1].split(",")]
    if len(a) != 16:
        raise ValueError("Unexpected denominator table length")
    for j in range(18):
        if inner:
            x = (a[j] if j < 16 else 0) + (a[j - 1] / K if 1 <= j <= 16 else 0)
            value = x / a[0]
        else:
            value = a[15 - j] / a[15] if j <= 15 else 0
        if S.expand(f[j] - value) != 0:
            raise ArithmeticError(("Denominator coefficient mismatch", inner, j))


def render():
    out = """import Mathlib.Data.Fin.VecNotation

/- Exact rational arrays generated by research/exterior/kerr_evans/lean_arb.py.
An atom is column, monomial index and signed numerator. The common denominator
includes the radial scale to the appropriate power. The cap is in units 10⁻¹².
The integer tests on these untrusted data are in EvansArbRows. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Arb

structure Atom where
  column : Fin 20
  kind : Fin 6
  num : ℤ

abbrev Row := List Atom

"""
    for name in ("inner", "outer"):
        dens, caps, names = [], [], []
        for d, rows in enumerate(coefficients(name == "inner")):
            exact, den, cap = degree(rows)
            names.append(f"{name}{d}")
            dens.append(den)
            caps.append(cap)
            out += f"def {names[-1]} : Fin 20 → Row := ![\n  "
            out += ",\n  ".join(
                "[" + ", ".join(f"⟨{j},{m},{n}⟩" for j, m, n in row) + "]"
                for row in exact
            )
            out += "]\n\n"
        out += f"def {name} : Fin 17 → Fin 20 → Row := {vec(names)}\n"
        out += f"def {name}Den : Fin 17 → ℕ := {vec(dens)}\n"
        out += f"def {name}Cap : Fin 17 → ℕ := {vec(caps)}\n\n"
    return out + "end PC3461.Evans.Arb\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate Lean arrays")
    args = parser.parse_args()
    expected = render()
    if args.write:
        PATH.write_text(expected)
    elif PATH.read_text() != expected:
        raise ArithmeticError("Generated radial coefficient tables disagree")
    print("Both 17 × 20 × 20 scaled coefficient arrays agree with the sparse tables.")
    for inner in (True, False):
        crosscheck(inner)
    print("All 13,600 matrix entries and 36 denominator coefficients agree with evans.system at symbolic w.")
