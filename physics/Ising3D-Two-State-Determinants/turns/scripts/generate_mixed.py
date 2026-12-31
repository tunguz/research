"""Generate the mixed-sign axis certificates, or check them with --check.

Run from the repository root with
    .venv/bin/python -B turns/scripts/generate_mixed.py [--check]

Each primitive polynomial G[n,k] represents the remainder of d^k E_n
modulo the monic sixth-order relation. The scalar factors satisfy
d[n,k] G[n,k] = m[n,k] rem(d^k E_n). No multiplier W[n,k] contains d.
"""

from argparse import ArgumentParser
from collections import defaultdict
from math import gcd
from pathlib import Path
import sys

from flint import fmpz, fmpz_mat, nmod_mat
import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research" / "directional_turns"))
import axis_mixed as mixed  # noqa: E402

DEGREE = 32
ORDERS = range(8, 19, 2)
PRIME = 32003


def equations(sign):
    """Clear the scalar denominators after exact division in the variable d."""
    assert sign in (-1, 1)
    a, x, y, d, z, h = mixed.VARS
    fourth = mixed.log_term(sign, 4)
    sixth = mixed.log_term(sign, 6)
    assert fourth == -2 * x**2 + 2 * y**2 - 4 * z
    assert sp.expand(sixth - 2 * a**2 * fourth + sign * (4 * d**2 + 16 * x * z)) == 0
    eq6 = sp.expand(sixth - 22 * h * fourth / 3)
    d2 = eq6.subs(d, 0) / (4 * sign)
    relation = sp.Poly(d**2 - d2, d, domain=sp.QQ[a, x, y, z, h])
    assert sp.expand(eq6 + 4 * sign * relation.as_expr()) == 0
    gs, scales = {}, {}
    for n in ORDERS:
        raw = mixed.log_term(sign, n) - fourth * mixed.PRESSURE[n] * h ** (n // 2 - 2) / 3
        for k in (0, 1):
            source = sp.Poly(d**k * raw, d, domain=relation.domain)
            remainder = source.rem(relation)
            assert remainder.degree() < 2
            eq = sp.Poly(remainder.as_expr(), *mixed.VARS, domain=sp.QQ)
            m, integral = eq.clear_denoms(convert=True)
            content, primitive = integral.primitive()
            common = gcd(int(m), int(content))
            m, content = int(m) // common, int(content) // common
            assert m > 0 and content > 0
            assert m * eq == content * primitive.to_field()
            gs[n, k] = {t: int(c) for t, c in primitive.terms()}
            scales[n, k] = m, content
    return gs, scales


def admissible(sign, t):
    a, _, y, d, _, _ = t
    return d < 2 and (a + d) % 2 == 0 and (y + (sign < 0) * d) % 2 == 0


def add_exponents(t, u):
    return tuple(i + j for i, j in zip(t, u, strict=True))


def solve(sign, gs):
    """Use the parity-filtered row order and modular pivots from axis_mixed.py."""
    basis = (t for t in mixed.monomials(DEGREE, mixed.WEIGHTS) if admissible(sign, t))
    ids = {m: j for j, m in enumerate(basis)}
    rows = []
    for n in ORDERS:
        for m in mixed.monomials(DEGREE - n, mixed.WEIGHTS):
            if admissible(sign, m):
                # The d^k factor has already been absorbed into G[n,k].
                rows.append(((n, m[3]), (*m[:3], 0, *m[4:])))
    matrix = nmod_mat(len(rows), len(ids), PRIME)
    for i, (key, m) in enumerate(rows):
        for t, c in gs[key].items():
            matrix[i, ids[add_exponents(m, t)]] = c % PRIME
    selected = mixed.pivots(matrix.transpose())
    columns = mixed.pivots(matrix)
    rank = len(columns)
    assert len(selected) == rank
    inverse = {j: i for i, j in enumerate(columns)}
    square = fmpz_mat(rank, rank)
    rhs = fmpz_mat(rank, 1)
    for k, i in enumerate(selected):
        key, m = rows[i]
        for t, c in gs[key].items():
            j = ids[add_exponents(m, t)]
            if j in inverse:
                square[inverse[j], k] = c
    power = DEGREE // 2 - 2
    target = {(0, 2, 0, 0, 0, power): 1, (0, 0, 2, 0, 0, power): -1,
              (0, 0, 0, 0, 1, power): 2}
    for t, c in target.items():
        if ids[t] in inverse:
            rhs[inverse[ids[t]], 0] = c
    sol = square.solve(rhs)
    den = fmpz(1)
    for k in range(rank):
        den = den.lcm(sol[k, 0].denominator)
    ws = {key: {} for key in gs}
    for k, i in enumerate(selected):
        key, m = rows[i]
        value = sol[k, 0] * den
        assert value.denominator == 1
        if value:
            ws[key][m] = int(value.numerator)
    return int(den), ws


def verify(gs, ws, den):
    """Check every coefficient without any parity or pivot restriction."""
    assert den > 0 and gs.keys() == ws.keys()
    total = defaultdict(int)
    for (n, k), g in gs.items():
        w = ws[n, k]
        for poly, weight, max_d in [(g, n + 3*k, 1), (w, DEGREE - n - 3*k, 0)]:
            for t, c in poly.items():
                assert c and t[3] <= max_d
                assert sum(i * j for i, j in zip(t, mixed.WEIGHTS, strict=True)) == weight
        for t, c in g.items():
            for m, v in w.items():
                total[add_exponents(t, m)] += c * v
    _, x, y, _, z, h = mixed.VARS
    actual = sp.Poly.from_dict(dict(total), *mixed.VARS, domain=sp.ZZ)
    expected = sp.Poly(den * h**14 * (x**2 - y**2 + 2 * z), *mixed.VARS, domain=sp.ZZ)
    assert actual == expected


def lean_poly(poly):
    return "[\n  " + ",\n  ".join(
        f"(e {a} {x} {y} {d} {z} {h}, {c})" for (a, x, y, d, z, h), c in poly.items()
    ) + "]"


def generate(name, sign):
    gs, scales = equations(sign)
    den, ws = solve(sign, gs)
    verify(gs, ws, den)
    result = [f"""import Turns.SparseBase

/-!
Mixed axis signs ({sign}, {-sign}, {-sign}), cutoff 18, weighted degree 32.
Generated by turns/scripts/generate_mixed.py.
Each Gₙₖ is the primitive part of the reduced d^k Eₙ.
The sum of Gₙₖ Wₙₖ is den H^14 (x² − y² + 2z).
-/

namespace Turns.Axis.{name}

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def e (a x y d z H : ℕ) : Var → ℕ
  | .a => a
  | .x => x
  | .y => y
  | .d => d
  | .z => z
  | .H => H

def den : ℤ := {den}
"""]
    for (n, k), g in gs.items():
        m, d = scales[n, k]
        tag = f"{n}_{k}"
        result.append(f"def G{tag} : Sparse.Poly := {lean_poly(g)}\n")
        result.append(f"def W{tag} : Sparse.Poly := {lean_poly(ws[n, k])}\n")
        result.append(f"def m{tag} : ℤ := {m}\ndef d{tag} : ℤ := {d}\n")
    result.append(f"end Turns.Axis.{name}\n")
    source = "\n".join(result)
    sizes = [(len(gs[key]), len(ws[key])) for key in gs]
    print(name, len(source.encode()), "bytes,", den.bit_length(), "denominator bits,",
          sum(i * j for i, j in sizes), "products,", sizes, flush=True)
    return source


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all coefficient checks are active")
    if hasattr(sys, "set_int_max_str_digits"):
        # The exact multipliers can exceed Python's default 4300-digit limit.
        sys.set_int_max_str_digits(20000)
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with existing files")
    args = parser.parse_args()
    for name, sign in (("MMinus18", -1), ("MPlus18", 1)):
        path = ROOT / "turns" / "Turns" / f"Axis{name}.lean"
        source = generate(name, sign)
        if args.check:
            if path.read_text(encoding="utf-8") != source:
                raise SystemExit(f"Generated data differ from {path}")
        else:
            path.write_text(source, encoding="utf-8")


if __name__ == "__main__":
    main()
