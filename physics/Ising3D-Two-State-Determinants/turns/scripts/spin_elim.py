"""Compute an exact degree-16 integer certificate for general spinor turns.

The weighted Macaulay matrix has 4823 rows and 4200 columns in degree 26.
Modular pivoting only selects a square subsystem for the rational solve.
The proof uses the final identity in the four variables a,m,n²,d², with
the homogenizing variable H set to 1. No rank claim is needed for the proof.

Use certificate() from the Lean data generator, or run this module with
--check to recompute and check the integer identity without writing files.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd
from pathlib import Path
import sys

from flint import ctx, fmpz, fmpz_mat, nmod_mat

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research" / "directional_turns"))
import onsager_spin_turns as s  # noqa: E402

DEGREE = 26
PRIME = 32003
ORDERS = tuple(range(6, 17, 2))


def add_exp(v, w):
    return tuple(x + y for x, y in zip(v, w, strict=True))


def pivots(matrix):
    """Read pivot columns in row-echelon order."""
    _, rank = matrix.rref(inplace=True)
    p = 0
    result = []
    for j in range(rank):
        while not matrix[j, p]:
            p += 1
        result.append(p)
        p += 1
    return result


def choose(eqs):
    """Use the same order of complementary monomials as the rank calculation."""
    basis = s.monomials(DEGREE, 5)
    cols = {e: i for i, e in enumerate(basis)}
    data = [(k, v) for k in ORDERS for v in s.monomials(DEGREE - k, 5)]
    g = nmod_mat(len(data), len(cols), PRIME)
    for i, (k, v) in enumerate(data):
        for e, c in eqs[k].items():
            g[i, cols[add_exp(v, e)]] = c % PRIME
    ixs = pivots(g.transpose())
    js = pivots(g)
    assert len(ixs) == len(js)
    return [data[i] for i in ixs], {basis[j]: i for i, j in enumerate(js)}


def solve(eqs, s4):
    """Solve for integer multiples of S4*H^11 after removing row contents."""
    data, ids = choose(eqs)
    rank = len(ids)
    matrix = fmpz_mat(rank, rank)
    rhs = fmpz_mat(rank, 1)
    content = {k: gcd(*row.values()) for k, row in eqs.items()}
    for i, (k, v) in enumerate(data):
        for e, c in eqs[k].items():
            j = ids.get(add_exp(v, e))
            if j is not None:
                matrix[j, i] = c // content[k]
    for e, c in s4.items():
        j = ids.get(e + (DEGREE // 2 - 2,))
        if j is not None:
            rhs[j, 0] = c
    sol = matrix.solve(rhs)
    den = fmpz(1)
    for i, (k, _) in enumerate(data):
        den = den.lcm((sol[i, 0] / content[k]).denominator)
    ws = {k: {} for k in ORDERS}
    for i, (k, v) in enumerate(data):
        q = (sol[i, 0] / content[k]) * den
        assert q.denominator == 1
        if q:
            # H has weight 2. Its exponent is fixed by the other four entries.
            assert v[:4] not in ws[k]
            ws[k][v[:4]] = int(q.numerator)
    return int(den), ws


def verify(traces, den, ws):
    """Check every coefficient of Σ W_k (S_k - z_k S_4) = den S_4 over ℤ."""
    total = defaultdict(int)
    assert den > 0 and tuple(ws) == ORDERS
    for k, w in ws.items():
        z = k * s.PRESSURE[k] / 12
        assert z.denominator == 1
        for v, c in w.items():
            for e, x in traces[k].items():
                total[add_exp(v, e)] += x * c
            for e, x in traces[4].items():
                total[add_exp(v, e)] -= z.numerator * x * c
    for v, c in traces[4].items():
        total[v] -= c * den
    assert not any(total.values())


def certificate():
    """Return the integer moment polynomials, common denominator and multipliers."""
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active")
    if s.STOP != 16:
        raise RuntimeError("The generator expects the rooted-walk cutoff 16")
    traces = s.rooted()
    old_threads = ctx.threads
    try:
        ctx.threads = 6
        den, ws = solve(s.equations(traces), traces[4])
    finally:
        ctx.threads = old_threads
    verify(traces, den, ws)
    return traces, den, ws


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the integer identity (default)")
    parser.parse_args()
    traces, den, ws = certificate()
    products = sum(len(w) * (len(traces[k]) + len(traces[4])) for k, w in ws.items())
    print(f"Verified degree 16 with {den.bit_length()} denominator bits and {products} products.")
