"""Generate the second-scale repeated-root certificate with python-flint.

By default, compare the regenerated Lean files with their checked-in copies.
Pass --write to replace them. See paper/reversal/repeated.tex, final subsection.
"""
import argparse
from collections import defaultdict
from math import comb, gcd, lcm, prod
from pathlib import Path

from flint import fmpz_mat, nmod_mat


DIRECTORY = Path(__file__).resolve().parents[1] / "Turns"
PRESSURE = {6: 11, 8: 125, 10: 1650, 12: 24044}
PRIME = 1_000_000_007
POWER = 6


def plus(*polys):
    result = defaultdict(int)
    for poly in polys:
        for e, c in poly.items():
            result[e] += c
    return {e: c for e, c in result.items() if c}


def scale(k, poly):
    return {e: k * c for e, c in poly.items() if k * c}


def times(p, q):
    result = defaultdict(int)
    for a, c in p.items():
        for b, d in q.items():
            result[tuple(i + j for i, j in zip(a, b, strict=True))] += c * d
    return {e: c for e, c in result.items() if c}


def triple(p, q, r):
    return times(times(p, q), r)


def table():
    """Compute -CT(t R'/R)/6 by integer convolution.

    Exponents in this step are u, b, eta, then the three z_j + z_j^-1.
    The first three exponents determine the power of t throughout.
    """
    def axis(j):
        return tuple(int(i == j) for i in range(3))

    L = [{(0, 0, 0, 0, 0, 0): 1, (1, 0, 0, *axis(j)): -1,
          (2, 0, 0, 0, 0, 0): 1} for j in range(3)]
    U = [{(0, 1, 0, *axis(j)): 1, (0, 0, 1, 0, 0, 0): 1} for j in range(3)]
    R = plus(triple(*L), scale(-2, triple(*U)),
             *(scale(-1, triple(L[j], U[j-1], U[j-2])) for j in range(3)))
    rows = [{} for _ in range(13)]
    for e, c in R.items():
        rows[e[0] + e[1] + 2*e[2]][e] = c
    assert rows[0] == {(0, 0, 0, 0, 0, 0): 1}

    derivative = [{}]
    result = {}
    for m in range(1, 13):
        B = plus(scale(m, rows[m]), *(scale(-1, times(rows[j], derivative[m-j]))
                                     for j in range(1, m)))
        derivative.append(B)
        ct = defaultdict(int)
        for (u, b, h, x, y, z), c in B.items():
            assert u + b + 2*h == m
            if not (x % 2 or y % 2 or z % 2):
                ct[u, b, h, 0] -= c * prod(comb(k, k // 2) for k in (x, y, z))
        assert all(t % 6 == 0 for t in ct.values())
        cm = {e: a // 6 for e, a in ct.items() if a}
        if m % 2 or m == 2:
            assert not cm
        else:
            result[m] = cm
    assert result[4] == {(2, 2, 0, 0): 8, (1, 1, 1, 0): 8,
                         (0, 0, 2, 0): 2, (0, 4, 0, 0): 4}
    assert {u: a for (u, b, _, _), a in result[6].items() if not b} == {2: 6, 0: 2}
    return result


def monomials(d):
    """Enumerate u, b, eta, xi exponents at weighted degree d."""
    for x in range(d // 2 + 1):
        for h in range((d - 2*x) // 2 + 1):
            for u in range(d - 2*x - 2*h + 1):
                yield u, d - 2*x - 2*h - u, h, x


def pivots(mat):
    _, rank = mat.rref(inplace=True)
    j = 0
    for i in range(rank):
        while not mat[i, j]:
            j += 1
        yield j
        j += 1


def choose_minor(matrix):
    """Use modular reduction only to select a small square system."""
    rows = sorted(set().union(*matrix))
    rowid = {e: i for i, e in enumerate(rows)}
    mat = nmod_mat(len(rows), len(matrix), PRIME)
    for j, vec in enumerate(matrix):
        for e, v in vec.items():
            mat[rowid[e], j] = v % PRIME
    target = len(matrix) - 1
    basis = list(pivots(mat))
    assert target not in basis
    ids = [j for i, j in enumerate(basis) if mat[i, target]]
    tr = nmod_mat(len(ids), len(rows), PRIME)
    for i, j in enumerate(ids):
        for e, v in matrix[j].items():
            tr[i, rowid[e]] = v % PRIME
    points = [rows[i] for i in pivots(tr)]
    assert len(ids) == len(points)
    return ids, points


def solve(c):
    """Recover rational cofactors and check the identity over the integers."""
    generators = {n: plus(c[n], times({(0, 0, 0, n // 2 - 2): -z}, c[4]))
                  for n, z in PRESSURE.items()}
    target = {(0, 0, 0, 0): 1}
    for _ in range(POWER):
        target = times(target, c[4])
    cols = [(n, e) for n in PRESSURE for e in monomials(4*POWER - n)]
    matrix = [times(generators[n], {e: 1}) for n, e in cols] + [target]
    ids, points = choose_minor(matrix)
    M = fmpz_mat([[matrix[j].get(e, 0) for j in ids] for e in points])
    b = fmpz_mat([[target.get(e, 0)] for e in points])
    coeffs = M.solve(b).entries()
    den = lcm(*(int(t.denominator) for t in coeffs))
    ws = {n: {} for n in PRESSURE}
    for j, t in zip(ids, coeffs, strict=True):
        n, e = cols[j]
        assert (t * den).denominator == 1
        ws[n][e] = int((t * den).numerator)
    assert gcd(den, *(t for w in ws.values() for t in w.values())) == 1

    # Recompute the full identity, including every row omitted from the minor.
    actual = plus(*(times(generators[n], w) for n, w in ws.items()))
    if not den or actual != scale(den, target):
        raise ArithmeticError("The weighted polynomial identity failed")
    return den, ws


def sparse(poly):
    return "[\n  " + ",\n  ".join(
        f"(powers {u} {b} {h} {x}, {c})"
        for (u, b, h, x), c in sorted(poly.items())
    ) + "]"


def lean_data(c):
    header = """import Turns.SparseBase

/-!
# Integral coefficients for the repeated root at the second scale

The variables are u, b, η, ξ, with weights 1, 1, 2, 2. Neither b nor η
has been normalized. The two remaining exponent slots are unused.
-/

namespace Turns.ReversalTriple.Exact

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def powers (u b η ξ : ℕ) : Axis.Var → ℕ
  | .a => u
  | .x => b
  | .y => η
  | .z => ξ
  | .d => 0
  | .H => 0
"""
    out = [header]
    for n, p in c.items():
        out.append(f"def C{n} : Sparse.Poly := {sparse(p)}\n")
    out.append("end Turns.ReversalTriple.Exact\n")
    return "\n".join(out)


def lean_cofactors(den, ws):
    header = """import Turns.ReversalTripleData

/-!
# Integer cofactors for the repeated-root exclusion

The weighted degree is 24. The sum of Wₙ times Cₙ − zₙ C₄ ξ^(n/2−2)
equals den times C₄⁶.
-/

namespace Turns.ReversalTriple.Exact

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
"""
    out = [header, f"def den : ℤ := {den}\n"]
    for n, w in ws.items():
        out.append(f"def W{n} : Sparse.Poly := {sparse(w)}\n")
    out.append("end Turns.ReversalTriple.Exact\n")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="compare with existing files (default)")
    mode.add_argument("--write", action="store_true", help="regenerate the Lean data files")
    args = parser.parse_args()
    c = table()
    den, ws = solve(c)
    outputs = {"ReversalTripleData.lean": lean_data(c),
               "ReversalTripleCofactors.lean": lean_cofactors(den, ws)}
    for name, text in outputs.items():
        path = DIRECTORY / name
        if args.write:
            path.write_text(text, encoding="utf-8")
        elif text != path.read_text(encoding="utf-8"):
            raise SystemExit(f"Generated data differ from {path}")
    print(f"Verified the degree-{4 * POWER} identity with "
          f"{sum(map(len, ws.values()))} cofactor terms.")


if __name__ == "__main__":
    main()
